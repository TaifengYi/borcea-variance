// Bound the amount of raw certificate data elaborated by each Lean process.
const fs=require('node:fs'), path=require('node:path');
const [name,widthText='100']=process.argv.slice(2), width=Number(widthText);
if(!/^DeferredOrdinary\d+$/.test(name??'')||!Number.isSafeInteger(width)||width<1) throw Error('Expected deferred degree module and a positive row count');
const full='Borcea/'+name+'.lean', source=fs.readFileSync(full,'utf8').replaceAll('\r','');
const moduleName='Borcea.'+name, ns='Borcea.LowDegreeCover.'+name, degree=Number(name.slice(16));
const start=source.indexOf('private def p'), table=source.indexOf('def table : OrdinaryTable ');
if(start<0||table<start)throw Error('Expected the original generated deferred module');
const head=source.slice(source.indexOf('namespace '),source.indexOf('def domain : Interval'));
const end='\nend '+ns+'\n', dir='Borcea/'+name;
fs.mkdirSync(dir,{recursive:true});
fs.writeFileSync(path.join(dir,'Core.lean'),source.slice(0,start)+end);
const rows=[...source.slice(start,table).matchAll(/^private def p(\d+) : TraceProfile :=[\s\S]*?(?=^private def p\d+ : TraceProfile :=|(?![\s\S]))/gm)]
  .map(m=>({id:Number(m[1]),source:m[0]}));
if(!rows.length||rows.some((r,i)=>i>0&&r.id<=rows[i-1].id))throw Error('Invalid deferred row ordering');
function lookup(xs,lo=0,hi=xs.length) {
  if(hi-lo===1){const id=xs[lo].id;return '(if id='+id+' then row'+id+' else none)';}
  const m=(lo+hi)>>1;
  return '(if id<'+xs[m].id+' then '+lookup(xs,lo,m)+' else '+lookup(xs,m,hi)+')';
}
const parts=[];
for(let j=0;j<rows.length;j+=width) {
  const cut=rows.slice(j,j+width), label='Part'+String(parts.length).padStart(2,'0'),symbol='rows'+label;
  const result=['import '+moduleName+'.Core','',head,...cut.map(r=>r.source),
    'def '+symbol+' (id : ℕ) : Option (OrdinaryRow domain) :=','  '+lookup(cut),end];
  fs.writeFileSync(path.join(dir,label+'.lean'),result.join('\n'));
  parts.push({label,symbol,first:cut[0].id});
}
function choose(lo,hi) {
  if(hi-lo===1)return parts[lo].symbol+' id';
  const m=(lo+hi)>>1;
  return '(if id<'+parts[m].first+' then '+choose(lo,m)+' else '+choose(m,hi)+')';
}
fs.writeFileSync(full,[...parts.map(p=>'import '+moduleName+'.'+p.label),'',head,
  'def table : OrdinaryTable '+degree+' :=','  ⟨domain,by decide +kernel,by decide +kernel,fun id =>',
  '    '+choose(0,parts.length)+'⟩',end].join('\n'));
console.log(name,rows.length+' rows in '+parts.length+' parts');
