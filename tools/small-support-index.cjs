// Build balanced lookup functions for the certified rows used in a finite cover.
// Copying the profile literal preserves its cheap kernel projections. Each copied
// profile is identified by definitional equality with its existing checked row.
const fs=require('node:fs');
const path=require('node:path');
const [packFile]=process.argv.slice(2);
if (!packFile) throw Error('Expected the path to a scalar proposal or compressed bank');
const pack=JSON.parse(fs.readFileSync(packFile,'utf8'));
const n=pack.degree;
const numbers=['Seven','Eight','Nine','Ten','Eleven','Twelve','Thirteen','Fourteen','Fifteen',
  'Sixteen','Seventeen','Eighteen','Nineteen','Twenty','TwentyOne','TwentyTwo','TwentyThree'];
if (!Number.isInteger(n) || n<7 || n>23) throw Error('Expected degree 7–23');
const word=numbers[n-7], bank='Degree'+n+'Ordinary';
const tokens=new Set(pack.leaves.flatMap(p=>p.path??[]));
const ids=parity=>Array.from(tokens).filter(i=>i%2===parity).map(i=>Math.floor(i/2)).sort((a,b)=>a-b);
const profiles=new Map(), dir=path.join('Borcea',bank);
for (const f of fs.readdirSync(dir).filter(f=>/^Part\d+\.lean$/.test(f))) {
  for (const m of fs.readFileSync(path.join(dir,f),'utf8').matchAll(/^private def p(\d+) : TraceProfile := (.+)$/gm))
    profiles.set(Number(m[1]),m[2].trim());
}
const ordinary=ids(0), existingCritical=new Set(Array.from(
  fs.readFileSync('Borcea/CriticalRayDegree'+word+'.lean','utf8').matchAll(/^def row(\d+) : Witness/gm),m=>Number(m[1])));
const critical=ids(1).filter(i=>existingCritical.has(i));
function tree(keys, expression) {
  if (keys.length===0) return 'none';
  if (keys.length===1) return '(if id='+keys[0]+' then some '+expression(keys[0])+' else none)';
  const mid=Math.floor(keys.length/2);
  return '(if id<'+keys[mid]+' then '+tree(keys.slice(0,mid),expression)+' else '+tree(keys.slice(mid),expression)+')';
}
const ns='Borcea.LowDegreeCover.SmallIndex'+n;
const preselected=process.env.BORCEA_INDEX_DEFERRED==='1';
const ordinaryImport=preselected?'DeferredOrdinary'+n:bank+'.Table';
const lines=['import Borcea.'+ordinaryImport,'import Borcea.CriticalRayDegree'+word,'import Borcea.LowDegreeSupportPath',
  '', 'namespace '+ns,'open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular','',
  'set_option maxRecDepth 32768','set_option maxHeartbeats 0','set_option Elab.async false',''];
if(preselected) {
  lines.push('def ordinary : OrdinaryTable '+n+' := '+ordinaryImport+'.table','');
} else {
  lines.push(
  'private theorem extract (id : ℕ) (p : TraceProfile)',
  '    (h : ('+bank+'.rawEntry id).map (fun r => r.p) = some p) : OrdinaryEvidence p '+bank+'.domain := by',
  '  cases e : '+bank+'.rawEntry id with',
  '  | none => simp [e] at h',
  '  | some row =>',
  '    have eq : row.p = p := by simpa [e] using h',
  '    exact eq ▸ row.checked','');
for (const id of ordinary) {
  if (!profiles.has(id)) throw Error('Missing checked ordinary profile '+id);
  lines.push('private def p'+id+' : TraceProfile := '+profiles.get(id),
    'private theorem valid'+id+' : OrdinaryEvidence p'+id+' '+bank+'.domain := extract '+id+' p'+id+' rfl','');
}
lines.push('def ordinary : OrdinaryTable '+n+' :=','  ⟨'+bank+'.domain, by decide +kernel, by decide +kernel, fun id =>',
  '    '+tree(ordinary,i=>'⟨p'+i+',valid'+i+'⟩')+'⟩','');
}
lines.push('open CriticalRayCertificate.Degree'+word+' in','def critical : CriticalBank := fun id =>',
  '  '+tree(critical,i=>'⟨row'+i+',CriticalRayCertificate.Degree'+word+'.valid'+i+'⟩'),'','end '+ns,'');
fs.writeFileSync('Borcea/SmallIndex'+n+'.lean',lines.join('\n'));
console.log(n, ordinary.length+' ordinary rows, '+critical.length+' critical rows');
