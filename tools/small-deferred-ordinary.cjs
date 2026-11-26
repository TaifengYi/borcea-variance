// Retain the certified profiles referenced by a finite bank. A failed guard
// returns none, exactly as a missing row does in OrdinaryTable.lookup.
const fs=require('node:fs'),path=require('node:path');
const [input]=process.argv.slice(2),pack=JSON.parse(fs.readFileSync(input,'utf8'));
const n=pack.degree, folder='Degree'+n+'Ordinary', name='DeferredOrdinary'+n;
const certify=process.env.BORCEA_DEFERRED_CERTIFY==='1';
const resolver=certify||process.env.BORCEA_DEFERRED_FAST==='1'?'DeferredFastOrdinaryRows':'DeferredOrdinaryRows';
if(!Number.isInteger(n)||n<7||n>23)throw Error('Expected a degree 7–23 register');
const want=new Set(pack.leaves.flatMap(l=>l.path).filter(i=>i%2===0).map(i=>i/2));
const original=path.join('Borcea',folder), rows=new Map();
for(const file of fs.readdirSync(original).filter(f=>/^Part\d+\.lean$/.test(f))) {
  const source=fs.readFileSync(path.join(original,file),'utf8');
  for(const match of source.matchAll(/^private def p(\d+) : TraceProfile := [^\n]*\n([\s\S]*?)(?=^private theorem checked\1\b)/gm)) {
    const id=Number(match[1]);
    if(!want.has(id))continue;
    const raw=match[0].trimEnd();
    const angular=raw.includes('private def cover'+id+' :');
    if(!angular&&(!raw.includes('private def neg'+id+' :')||!raw.includes('private def pos'+id+' :')))
      throw Error('Unrecognized certificate '+id);
    const def='private def row'+id+' : Option (OrdinaryRow domain) :=';
    if(certify) {
      const checked=angular?'  .angular cover'+id+' (RadialCover.of_fast (by decide +kernel))':
        '  .rays pos'+id+' neg'+id+' rfl (by decide +kernel) (by decide) (by decide)\n'+
        '    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))';
      rows.set(id,[raw,'private theorem checked'+id+' : OrdinaryEvidence p'+id+' domain :=',checked,
        def,'  some ⟨p'+id+',checked'+id+'⟩',''].join('\n'));
    } else {
      rows.set(id,[raw,def,'  '+resolver+'.'+(angular?'angular p'+id+' domain cover'+id:
        'rays p'+id+' domain pos'+id+' neg'+id),''].join('\n'));
    }
  }
}
const ids=[...rows.keys()].sort((a,b)=>a-b);
const domain=fs.readFileSync(path.join(original,'Rows.lean'),'utf8').match(/^def domain : Interval := (.+)$/m)?.[1].trim();
if(!domain)throw Error('Missing ordinary domain');
const out=['import Borcea.'+resolver,'','namespace Borcea.LowDegreeCover.'+name,
  'open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular',
  'set_option maxRecDepth 65536','set_option maxHeartbeats 0','set_option Elab.async false','',
  'def domain : Interval := '+domain,''];
for(const i of ids)out.push(rows.get(i));
function lookup(lo,hi){
  if(lo===hi)return 'none';
  if(hi-lo===1)return '(if id='+ids[lo]+' then row'+ids[lo]+' else none)';
  const mid=(lo+hi)>>1;
  return '(if id<'+ids[mid]+' then '+lookup(lo,mid)+' else '+lookup(mid,hi)+')';
}
out.push('def table : OrdinaryTable '+n+' :=','  ⟨domain,by decide +kernel,by decide +kernel,fun id =>',
  '    '+lookup(0,ids.length)+'⟩','','end Borcea.LowDegreeCover.'+name,'');
fs.writeFileSync('Borcea/'+name+'.lean',out.join('\n'));
console.log({degree:n,requested:want.size,provided:ids.length});
