// Export a pruned region bank through the already serialized entries. A selected
// source proof module supplies its proved rows by Bank.valid.
const fs = require('node:fs');
const path = require('node:path');
const cp = require('node:child_process');
const [name, packName, transcriptName, options='',ancestor,ancestorPack,ancestorOptions=''] = process.argv.slice(2);
const pack = JSON.parse(fs.readFileSync(packName,'utf8'));
if (!/^SmallBank\d+$/.test(name)||!Array.isArray(pack.sourceIndices)) throw Error('Expected a pruned bank');
const variant=process.env.BORCEA_PRUNED_VARIANT??'PrunedStaged';
if(!/^[A-Z][A-Za-z0-9]*$/.test(variant))throw Error('Invalid variant');
const src='Staged'+name, dest=variant+name, dir=path.join('Borcea',dest);
const hints = new Map(fs.readFileSync(transcriptName,'utf8').trim().split(/\r?\n/).map(line=>{
  const [i,h] = line.split(' ');
  if(!/^\d+$/.test(i)||!/^\d+$/.test(h)) throw Error('Invalid witness');
  return [Number(i),h];
}));
const scratch=path.join('.lake','low-degree-cover',dest+'-hints.tsv');
fs.writeFileSync(scratch,pack.sourceIndices.map((id,i)=>{
  if(!hints.has(id)) throw Error('Missing source witness '+id);
  return i+' '+hints.get(id);
}).join('\n')+'\n');
cp.execFileSync(process.execPath,['tools/stage-small-bank.cjs','export',name,packName,scratch],{
  env:{...process.env,BORCEA_SMALL_VARIANT:variant,BORCEA_SMALL_GROUP:'768',
    BORCEA_SMALL_INDEX:'1',BORCEA_SMALL_ASYNC:'1'},stdio:'inherit'
});
const chunk=48, part=n=>'part'+String(n).padStart(3,'0');
const group=n=>'Proof'+String(n).padStart(3,'0');
function proofs(options,base) {
const out=new Map();
for(const item of options.split(',').filter(Boolean)) {
  const m=item.match(/^(\d+)(?:-(\d+))?(?::([A-Za-z0-9]+))?$/);
  if(!m) throw Error('Expected comma-separated proof groups with an optional namespace suffix');
  const family=m[3]||base;
  for(let k=Number(m[1]);k<=Number(m[2]||m[1]);k++) {
    const source=fs.readFileSync(path.join('Borcea',family,group(k)+'.lean'),'utf8');
    for(const p of source.matchAll(/^theorem (part\d+)_ok\b/gm)) out.set(p[1],{family,k});
  }
}
return out;
}
const proofAt=proofs(options,src);
const carried=new Map();
if(ancestor){
  const old=JSON.parse(fs.readFileSync(ancestorPack,'utf8')), checks=proofs(ancestorOptions,ancestor);
  old.sourceIndices.forEach((id,i)=>{
    const p=part(Math.floor(i/chunk)), check=checks.get(p);
    if(check)carried.set(id,{...check,base:ancestor,p,index:i});
  });
}
function split(lo,hi,leaf,join) {
  if(hi-lo===1) return leaf(lo);
  const mid=Math.floor((lo+hi)/2);
  return join(mid,split(lo,mid,leaf,join),split(mid,hi,leaf,join));
}
const original=id=>part(Math.floor(id/chunk));
function evidence(id){
  const p=original(id),e=proofAt.get(p);
  return e?{...e,base:src,p,index:id}:carried.get(id);
}
const n=pack.regions.length, numParts=Math.ceil(n/chunk);
let assigned=0;
const data=path.join(dir,'Data.lean');
const literals=fs.readFileSync(data,'utf8');
fs.writeFileSync(path.join('.lake','low-degree-cover',dest+'-literal-data.lean'),literals);
const text=literals.replace('import Borcea.FastCover','import Borcea.'+src+'.Data')
  .replace(/def (part\d+) : Bank := fastCoverBank% (\d+)\n(?:  "[^"]*"\n)+/g,(_all,p,start)=>{
    const lo=Number(start), hi=Math.min(lo+chunk,n);
    return 'def '+p+' : Bank := '+split(lo,hi,i=>{
      const id=pack.sourceIndices[i];
      return '(.one ('+src+'.'+original(id)+'.get '+id+'))';
    },(mid,l,r)=>'(.join '+mid+' '+l+' '+r+')')+'\n';
  });
fs.writeFileSync(data,text);
for(let j=0;j<numParts;j+=16) {
  const file=path.join(dir,group(j/16)+'.lean'), imports=new Set();
  let srcText=fs.readFileSync(file,'utf8');
  for(let k=j;k<Math.min(j+16,numParts);k++) {
    const lo=k*chunk,hi=Math.min(lo+chunk,n);
    if(!pack.sourceIndices.slice(lo,hi).some(evidence)) continue;
    const expr=split(lo,hi,i=>{
      const id=pack.sourceIndices[i],entry=evidence(id);
      if(!entry) return '(by decide +kernel)';
      assigned++;
      imports.add('import Borcea.'+entry.family+'.'+group(entry.k));
      return '('+entry.base+'.'+entry.p+'.valid '+entry.family+'.'+entry.p+'_ok '+entry.index+')';
    },(_mid,l,r)=>'(Bool.and_eq_true_iff.mpr ⟨'+l+','+r+'⟩)');
    const pattern=new RegExp('theorem '+part(k)+'_ok : '+part(k)+'\\.test checkLeaf=true :=\\s*by\\s+decide \\+kernel');
    if(!pattern.test(srcText)) throw Error('Missing generated declaration for '+part(k));
    srcText=srcText.replace(pattern,
      'theorem '+part(k)+'_ok : '+part(k)+'.test checkLeaf=true :=\n  '+expr);
  }
  fs.writeFileSync(file,[...imports,srcText].join('\n'));
}
if(assigned!==pack.sourceIndices.filter(evidence).length) throw Error('Incomplete source reuse');
console.log(JSON.stringify({degree:pack.degree,kept:n,inherited:assigned}));
