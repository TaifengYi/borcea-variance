// Store an ordinary row's already verified profile once, so scalar cells can
// project the same profile without reducing its ray or angular guard again.
const fs = require('node:fs');
const path = require('node:path');
const [family, ...parts] = process.argv.slice(2);
const match = /^DeferredOrdinary(\d+)$/.exec(family ?? '');
if (!match || !parts.length || parts.some(part => !/^Part\d+$/.test(part)))
  throw new Error('Expected a deferred ordinary family and one or more compact part names');
const ordinary = path.join('Borcea', 'Degree' + match[1] + 'Ordinary');
const profiles = new Map();
for (const part of fs.readdirSync(ordinary).filter(name => /^Part\d+\.lean$/.test(name))) {
  const content = fs.readFileSync(path.join(ordinary, part), 'utf8');
  for (const row of content.matchAll(/^private def p(\d+) : TraceProfile := ([^\r\n]+)/gm))
    profiles.set(row[1], row[2]);
}
const extract = [
  'private def signature (p : TraceProfile) : List ℚ :=',
  '  [p.num,p.den,p.k,p.d,p.L,p.C,p.mark.lo,p.mark.hi,p.ell,p.budget,p.others]',
  '',
  'private theorem signature_injective : Function.Injective signature := by',
  '  rintro ⟨⟨a,b,c,d,e,f,⟨g,h⟩⟩,i,j,k⟩ ⟨⟨a\',b\',c\',d\',e\',f\',⟨g\',h\'⟩⟩,i\',j\',k\'⟩ eq',
  '  simpa [signature, and_assoc] using eq',
  '',
  'private theorem evidenceOfProfile {p : TraceProfile} {row : Option (OrdinaryRow domain)}',
  '    (ok : row.map (fun r => signature r.p) = some (signature p)) : OrdinaryEvidence p domain := by',
  '  cases row with',
  '  | none => simp at ok',
  '  | some r =>',
  '    have same : r.p = p := signature_injective (by simpa using ok)',
  '    exact same ▸ r.checked',
  ''
].join('\n');
for (const part of parts) {
  const file = path.join('Borcea',family,part+'.lean');
  const source = fs.readFileSync(file,'utf8');
  if (source.includes('private theorem evidenceOfProfile ')) continue;
  let count = 0;
  const transformed = source.replace(/^private def row(\d+) : Option \(OrdinaryRow domain\) := (ordinaryRow% domain "[^\r\n]*")$/gm,
    (_, id, literal) => {
      if (!profiles.has(id)) throw new Error('Missing source profile '+id);
      const first = count++ === 0 ? extract+'\n' : '';
      return first+[
        'private def profile'+id+' : TraceProfile := '+profiles.get(id),
        'private def raw'+id+' : Option (OrdinaryRow domain) := '+literal,
        'private theorem verified'+id+' : OrdinaryEvidence profile'+id+' domain :=',
        '  evidenceOfProfile (row := raw'+id+') (by decide +kernel)',
        'private def row'+id+' : Option (OrdinaryRow domain) := some ⟨profile'+id+', verified'+id+'⟩',
        ''
      ].join('\n');
    });
  if (!count) throw new Error('No compact ordinary literals in '+file);
  fs.writeFileSync(file,transformed);
  console.log(family+'.'+part, count+' cached ordinary evidence rows');
}
