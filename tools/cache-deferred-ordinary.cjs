// Cache certified profile projections and prove the resulting table equal to the original.
const fs=require('node:fs'), path=require('node:path');
const [nText,file,register,loText,hiText,limitText,override]=process.argv.slice(2), n=Number(nText);
if(!Number.isInteger(n)||n<7||n>23||!file)throw Error('Expected degree and a runtime .rows certificate');
const candidate='DeferredOrdinary'+n, base=process.env.BORCEA_CACHE_BASE??candidate;
if(!/^[A-Z][A-Za-z0-9]*$/.test(base))throw Error('Invalid source table module');
let data=fs.readFileSync(file,'utf8').trim().split(/\r?\n/).map(line=>line.split(' ').slice(0,12));
if(register){
  const pack=JSON.parse(fs.readFileSync(register,'utf8'));
  const lo=Number(loText),hi=Number(hiText),limit=Number(limitText);
  if(pack.degree!==n||![lo,hi,limit].every(Number.isSafeInteger)||lo<0||hi<=lo||hi>pack.leaves.length||limit<1)
    throw Error('Invalid cache selection bounds');
  const uses=new Map();
  for(const entry of pack.leaves.slice(lo,hi))for(const key of entry.path??[])if(key%2===0){
    const i=key/2;uses.set(i,1+(uses.get(i)??0));
  }
  if(base!==candidate){
    const dir=path.join('Borcea',base);
    for(const file of fs.readdirSync(dir).filter(f=>/^Part\d+\.lean$/.test(f))){
      for(const m of fs.readFileSync(path.join(dir,file),'utf8').matchAll(/^private def p(\d+) : TraceProfile/gm))uses.delete(Number(m[1]));
    }
  }
  const top=new Set([...uses.keys()].sort((a,b)=>uses.get(b)-uses.get(a)||a-b).slice(0,limit));
  data=data.filter(row=>top.has(Number(row[0])));
}
data.sort((a,b)=>Number(a[0])-Number(b[0]));
const family=override??'CachedOrdinary'+n, mod='Borcea.'+family;
if(!/^[A-Z][A-Za-z0-9]*$/.test(family)||!data.length)throw Error('Invalid cache module');
const ns='Borcea.LowDegreeCover.'+family, dir=path.join('Borcea',family);
fs.mkdirSync(dir,{recursive:true});
const imports=['import Borcea.OrdinaryCache','import Borcea.'+base];
const begin=['','namespace '+ns,'open FiniteCells FiniteExclusions.OrdinaryAngular',
  'set_option maxRecDepth 65536','set_option maxHeartbeats 0','set_option Elab.async false',''];
const end=['','end '+ns,''];
const source=base+'.table';
function balanced(entries,lo=0,hi=entries.length) {
  if(hi-lo===1)return entries[lo].expr;
  const mid=(lo+hi)>>1;
  return '(.join '+entries[mid].id+' '+balanced(entries,lo,mid)+' '+balanced(entries,mid,hi)+')';
}
const chunk=64, groups=[];
const q=x=>x.includes('/')||x.startsWith('-')?'('+x+')':x;
for(let k=0;k<data.length;k+=chunk) {
  const rows=data.slice(k,k+chunk), group='Part'+String(groups.length).padStart(2,'0');
  const body=[...imports,...begin], entries=[];
  for(const r of rows) {
    const [id,num,den,a,b,L,C,lo,hi,ell,budget,others]=r;
    if(!others)throw Error('Incomplete ordinary profile '+id);
    const base='⟨'+[num,den,a,b,L,C].map(q).join(',')+',⟨'+q(lo)+','+q(hi)+'⟩⟩';
    body.push('private def p'+id+' : TraceProfile := ⟨'+base+','+q(ell)+','+q(budget)+','+others+'⟩',
      'private theorem valid'+id+' : ('+source+'.getRow '+id+').map (fun r => r.p) = some p'+id+' :=',
      '  OrdinaryCache.profile_eq (by decide +kernel)','');
    entries.push({id,expr:'(.one '+id+' p'+id+' valid'+id+')'});
  }
  body.push('def tree'+group+' : OrdinaryCache.Index '+source+'.getRow := '+balanced(entries));
  fs.writeFileSync(path.join(dir,group+'.lean'),[...body,...end].join('\n'));
  groups.push({id:rows[0][0],expr:'tree'+group,group});
}
const body=[...groups.map(g=>'import '+mod+'.'+g.group),...begin,
  'private def tree : OrdinaryCache.Index '+source+'.getRow := '+balanced(groups),'',
  'def table : OrdinaryTable '+n+' := OrdinaryCache.table '+source+' tree','',
  'theorem table_eq : table = '+candidate+'.table := '+(base===candidate?'OrdinaryCache.table_eq ..':
    '(OrdinaryCache.table_eq '+source+' tree).trans '+base+'.table_eq'),...end];
fs.writeFileSync('Borcea/'+family+'.lean',body.join('\n'));
console.log(family,data.length+' rows, '+groups.length+' cache proof modules');
