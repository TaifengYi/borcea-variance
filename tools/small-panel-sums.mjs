// Split staged small-degree checker shards without changing their data or
// geometry. Usage: node tools/small-panel-sums.mjs StagedSmallBank7 0 1
// A Stream shard may be converted as soon as its input transcript is available.
import fs from 'node:fs';
import path from 'node:path';
import {verifiedRecord} from './panel-sums.mjs';

const [family,...groups]=process.argv.slice(2);
if (!/^[A-Z][A-Za-z0-9]*Bank\d+$/.test(family??'')) throw Error('Expected a staged small bank family');
const n=Number(family.match(/\d+$/)[0]), m=n-1, target='Sum'+family;
if(n<7||n>23) throw Error('Expected a degree from 7 through 23');
const input=path.join('Borcea',family), out=path.join('Borcea',target);
fs.mkdirSync(out,{recursive:true});
const prefix='Borcea.LowDegreeCover.',sourceNS=prefix+family,ns=prefix+target;
const modules=fs.readdirSync(input);
const source=name=>fs.readFileSync(path.join(input,name+'.lean'),'utf8').replaceAll('\r\n','\n');
function write(name,content) {
  const file=path.join(out,name+'.lean');
  if (!fs.existsSync(file)||fs.readFileSync(file,'utf8')!==content) fs.writeFileSync(file,content);
}
const header='set_option maxRecDepth 65536\nset_option maxHeartbeats 0\nset_option Elab.async false\n';
function parts(src) {
  return [...src.matchAll(/^def (part\d+) : Bank := fastCoverBank% (\d+)\s+((?:"[\d, ]+"\s*)+)/gm)]
    .map(match=>({part:match[1],start:Number(match[2]),decl:match[0].trimEnd(),
      hints:[...match[3].matchAll(/(\d+)(?:,\d+){8}/g)].map(x=>BigInt(x[1]))}));
}
function decode(tag) {
  if (tag%2n===0n) return null;
  const code=tag/2n, N=(code>>400n)%512n, profiles=code>>409n;
  const mask=profiles% (1n<<(2n*N)), extra=profiles>>(2n*N);
  if (extra===0n) return null;
  const payload=extra-1n;
  const fields=Array.from({length:7},(_,i)=>{
    const x=(payload>>(64n*BigInt(i)))% (1n<<64n);
    return (i<3 ? (x%2n===0n ? x/2n : -(x/2n+1n)) : x).toString();
  });
  return {N,mask,fields};
}
function tree(items,lo=0,hi=items.length) {
  if (hi-lo===1) return items[lo];
  const mid=(lo+hi)>>1;
  return '(.join '+tree(items,lo,mid)+' '+tree(items,mid,hi)+')';
}
let data;
function fullParts() {
  const literal=path.join('.lake','low-degree-cover',family+'-literal-data.lean');
  if(fs.existsSync(literal)) return parts(fs.readFileSync(literal,'utf8').replaceAll('\r\n','\n'));
  const src=source('Data'), direct=parts(src), providers=new Map();
  const shared=[...src.matchAll(/^def (part\d+) : Bank := (\(\.join[^\n]*|\.one[^\n]*)$/gm)];
  for(const [,part,entries] of shared) {
    const refs=[...entries.matchAll(/\.one \((\w+)\.(part\d+)\.get (\d+)\)/g)];
    if(!refs.length) throw Error('Missing referenced rows in '+part);
    const hints=refs.map(([,provider,line,row])=>{
      if(!providers.has(provider)) {
        const content=fs.readFileSync(path.join('Borcea',provider,'Data.lean'),'utf8').replaceAll('\r\n','\n');
        providers.set(provider,new Map(parts(content).map(r=>[r.part,r])));
      }
      const parent=providers.get(provider).get(line);
      if(!parent||Number(row)<parent.start||Number(row)>=parent.start+parent.hints.length)
        throw Error('Invalid shared bank row '+provider+'.'+line+'.'+row);
      return parent.hints[Number(row)-parent.start];
    });
    direct.push({part,start:Number(part.slice(4))*48,hints});
  }
  return direct;
}
function convert(id) {
  const index=String(id).padStart(3,'0'), stream='Stream'+index, proof='Proof'+index,pure='Pure'+index;
  const streamed=modules.includes(stream+'.lean');
  const raw=source(streamed?stream:'Physical');
  const match=raw.match(/^def checkLeaf : Hint → Cell → Bool := (Staged|FastReplay)\.leaf (.+)$/m);
  if (!match) throw Error('Expected a staged or fast checker in '+family);
  const fast=match[1]==='FastReplay',checker=fast?'SmallFastSumReplay.mesh_fast':'SmallSumReplay.mesh_staged';
  const bridge='Borcea.'+(fast?'SmallFastSumReplay':'SmallPanelSumReplay');
  const groupsNS='Borcea.PanelSum.'+target+pure;
  const arithmetic=['import Borcea.PanelSum','','namespace '+groupsNS,'','set_option maxHeartbeats 0',''];
  let emitted,available;
  if (streamed) {emitted=parts(raw);available=emitted.map(s=>s.part);}
  else {
    data??=fullParts();
    available=[...source(proof).matchAll(/^theorem (part\d+)_ok\b/gm)].map(x=>x[1]);
    const selected=new Set(available);
    emitted=data.filter(x=>selected.has(x.part));
  }
  if (!available.length || emitted.length!==available.length) throw Error('Missing bank parts for '+proof);
  const mod='Borcea.'+target+'.';
  const body=streamed
    ? [raw.slice(0,raw.indexOf('namespace ')).trimEnd(),'import '+bridge,'import '+mod+pure,'',
       'namespace '+ns+'.'+stream,'','open FiniteCells FiniteExclusions FastCover',header,match[0],'']
    : ['import Borcea.'+family+'.Physical','import '+bridge,'import '+mod+pure,'',
       'namespace '+ns,'','open FiniteCells FiniteExclusions '+sourceNS,header];
  for (const {part,start,decl,hints} of emitted) {
    const rows=hints.map((hint,j)=>{
      const r=decode(hint);
      if (!r) return '.plain';
      const name='r'+(j+start);
      arithmetic.push(verifiedRecord(name,r.fields,m,r.N,r.mask));
      return '(.quadrature '+groupsNS+'.'+name+')';
    });
    if (streamed) body.push(decl,'');
    const p=(streamed?'':sourceNS+'.')+part;
    body.push('theorem '+part+'_ok : '+p+'.test checkLeaf=true :=',
      '  SmallSumReplay.verify_sound ('+checker+' '+match[2]+') '+p+' '+tree(rows)+' (by decide +kernel)','');
  }
  arithmetic.push('','end '+groupsNS,'');
  write(pure,arithmetic.join('\n'));
  body.push('end '+ns+(streamed?'.'+stream:''),'');
  write(streamed?stream:proof,body.join('\n'));
  if(streamed) {
    const link=['import Borcea.'+family+'.Physical','import '+mod+stream,'','namespace '+ns,'','open '+sourceNS,header];
    for(const part of available) link.push('theorem '+part+'_ok : '+sourceNS+'.'+part+'.test checkLeaf=true := '+stream+'.'+part+'_ok','');
    link.push('end '+ns,''); write(proof,link.join('\n'));
  }
  console.log(target+' '+proof+': '+emitted.length+' parts, '+arithmetic.filter(line=>line.startsWith('def ')).length+' mesh records');
}
const all=[...new Set(modules.flatMap(f=>f.match(/^(?:Stream|Proof)(\d+)\.lean$/)?.[1]??[]))].sort();
for(const g of groups.length?groups:all) {
  if (!/^\d+$/.test(g)) throw Error('Expected numeric group');
  convert(Number(g));
}
if(modules.includes('Complete.lean')&&modules.some(name=>/^Proof\d+\.lean$/.test(name))) {
  const old=source('Complete');
  const c=old.replace(/^import Borcea\.\w+\.(Proof\d+)$/gm,(line,proof)=>
      fs.existsSync(path.join(out,proof+'.lean'))?'import Borcea.'+target+'.'+proof:line)
    .replace('namespace '+sourceNS,'namespace '+ns+'\nopen '+sourceNS).replace('end '+sourceNS,'end '+ns);
  write('Complete',c);
}
