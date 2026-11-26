// Produce a proof-bearing lookup with local guards. The physical checker can use
// it independently of the ordinary input modules that precheck all table entries.
const fs=require('node:fs'),path=require('node:path');
const [name]=process.argv.slice(2);
if(!/^(?:SmallBank|PrunedBank|RefinedSmallBank)\d+$/.test(name??''))throw Error('Expected a numerical bank');
const n=Number(name.match(/\d+$/)[0]),family='Guarded'+name;
const raw=path.join('.lake','low-degree-cover',family+'.params');
require('./read-small-tables.cjs')(path.join('Borcea',name),raw);
const [es,ls,ps,paths,ms,fs0,lg]=fs.readFileSync(raw,'utf8').trimEnd().split(/\r?\n/);
const rat=s=>{const [a,b]=s.split('/');return b==='1'?'('+a+')':'('+a+'/'+b+')'};
const pair=s=>'('+s.split(',').map(rat).join(',')+')';
const groups=[
  ['en','DegreeEnergyRow '+n,es.split('|').map(s=>'ReadTables.guardedEnergy '+n+' '+pair(s))],
  ['lg','LogRow',ls.split('|').map(s=>'ReadTables.guardedLog '+pair(s))],
  ['pw','PowerRow',ps.split('|').map(s=>'ReadTables.guardedPower '+pair(s))],
  ['pt','List ℕ',paths.split('|').map(s=>'['+s+']')],
  ['ms','ℚ',ms.split('|').map(rat)],['fa','ℚ',fs0.split('|').map(rat)]];
function tree(lo,hi,item,point) {
  if(hi-lo===1)return item(lo);
  const mid=(lo+hi)>>1;
  return '(if i<'+point(mid)+' then '+tree(lo,mid,item,point)+' else '+tree(mid,hi,item,point)+')';
}
const ns='Borcea.LowDegreeCover.'+family,out=['import Borcea.SmallReadTables','','namespace '+ns,
  'open FiniteExclusions','set_option maxRecDepth 65536','set_option maxHeartbeats 0',''];
for(const [tag,type,values] of groups){
  const size=96, chunks=Math.ceil(values.length/size);
  for(let j=0;j<chunks;j++) out.push('private def '+tag+j+' (i : ℕ) : '+type+' :=',
    '  '+tree(j*size,Math.min(values.length,(j+1)*size),i=>values[i],i=>i),'');
  out.push('private def '+tag+' (i : ℕ) : '+type+' :=',
    '  '+tree(0,chunks,j=>tag+j+' i',j=>j*size),'');
}
out.push('def tables : SmallTables '+n+' := ⟨⟨en,lg,pw,'+rat(lg)+',by decide +kernel⟩,pt,ms,fa⟩','','end '+ns,'');
fs.writeFileSync(path.join('Borcea',family+'.lean'),out.join('\n'));
console.log('Borcea.'+family);
