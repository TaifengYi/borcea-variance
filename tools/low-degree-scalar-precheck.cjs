// Evaluate the exact Lean scalar predicates on every leaf before the slower
// kernel proof replay. All accepted final block proofs still use decide +kernel.
const fs=require('node:fs');
const path=require('node:path');
const [folder,output]=process.argv.slice(2);
if(!output)throw new Error('Expected generated module directory and local Lean output');
const blocks=fs.readdirSync(folder).filter(s=>/^Block\d+\.lean$/.test(s)).sort();
const first=fs.readFileSync(path.join(folder,blocks[0]),'utf8');
const pre=first.slice(0,first.indexOf('private def tree :'));
const ns=first.match(/^namespace ([\w.]+)/m)[1];
const general=ns.endsWith('SixScalar');
const lines=[pre,'','private def miss (t : Tree) (b : Cell) : List (Nat × Cell) :=',
  '  match t with','  | .leaf code => if '+(general?'degreeChecks tables Degree6Ordinary.table':'scalarChecks tables')+
  ' ⟨code⟩ b then [] else [(code,b)]',
  '  | .split axis l r => miss l (b.halve Interval.left axis) ++ miss r (b.halve Interval.right axis)',''];
const tasks=[];
for(const part of blocks){
  const i=Number(part.slice(5,-5)),s=fs.readFileSync(path.join(folder,part),'utf8');
  const start=s.indexOf('private def tree :'),stop=s.indexOf('\ntheorem tile');
  const cell=s.slice(stop).match(/ : (?:Covered|DegreeCovered \d+) (.+) :=/)[1];
  lines.push(s.slice(start,stop).replace('private def tree :','private def tree'+i+' :'));
  tasks.push('  (tree'+i+', '+cell+')');
}
lines.push('private def tasks : Array (Tree × Cell) := #[',tasks.join(',\n'),']','','#eval do',
  '  let mut total := 0','  let mut i := 0','  for (tree,box) in tasks do',
  '    let bad := miss tree box','    if !bad.isEmpty then',
  '      IO.println s!"failed block {i}, count {bad.length}"','      for (code,c) in bad.take 3 do',
  '        IO.println s!"rule={code%32} code={code} a={c.a.lo}..{c.a.hi} r={c.r.lo}..{c.r.hi} s={c.s.lo}..{c.s.hi} M={c.m.lo}..{c.m.hi}"',
  '    total := total+bad.length','    i := i+1','  IO.println s!"total failing leaves {total}"','','end '+ns);
fs.writeFileSync(output,lines.join('\n')+'\n');
