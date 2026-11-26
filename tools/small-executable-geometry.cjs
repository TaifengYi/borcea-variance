// Attach the actual Lean dyadic coverage check to a runtime bank precheck.
const fs=require('node:fs');
const [register,program]=process.argv.slice(2),pack=JSON.parse(fs.readFileSync(register,'utf8'));
const text=fs.readFileSync(program,'utf8');
if(text.includes('private def checkGeometry')) process.exit(0);
const csv=text.match(/IO\.FS\.lines "([^"]+\.csv)"/)?.[1];
if(!csv||!text.includes('private def readEntry')||!text.includes('#eval show IO Unit from do'))
  throw Error('Expected a runtime, raw-row bank precheck');
const geometry=program.replace(/\.lean$/,'.geom'),tokens=[];
function emit(t){
  if(typeof t==='number'){tokens.push(String(t));return;}
  emit(t[1]);emit(t[2]);tokens.push('arsm'[t[0]]);
}
emit(pack.coverage);
const lines=[];
for(let i=0;i<tokens.length;i+=80)lines.push(tokens.slice(i,i+80).join(' '));
fs.writeFileSync(geometry,lines.join('\n')+'\n');
const code=[
  'private def checkGeometry : IO Unit := do',
  '  let rows ← (← IO.FS.lines "'+csv+'").mapM readEntry',
  '  let mut stack : List Tree := []',
  '  for line in ← IO.FS.lines "'+geometry.replaceAll('\\','/')+'" do',
  '    for t in line.splitOn " " do',
  '      if let some i := t.toNat? then',
  '        if rows.size ≤ i then throw <| IO.userError "Out-of-range geometry row"',
  '        stack := .leaf i :: stack',
  '      else',
  '        let kind : Option Axis := match t with',
  '          | "a" => some .a | "r" => some .r | "s" => some .s | "m" => some .m | _ => none',
  '        let some axis := kind | throw <| IO.userError "Invalid geometry axis"',
  '        let r :: l :: tail := stack | throw <| IO.userError "Missing subdivision children"',
  '        stack := .split axis l r :: tail',
  '  let [tree] := stack | throw <| IO.userError "Malformed subdivision"',
  '  let domain : FastCover.Region := ⟨⟨0,5*2^32⟩,⟨0,2^32⟩,⟨0,2^32⟩,⟨0,2^32⟩⟩',
  '  unless FastCover.check (fun i => (rows[i]?.getD default).region) tree domain do',
  '    throw <| IO.userError "Dyadic coverage failed"',
  '  IO.println s!"Degree '+pack.degree+' geometry accepted, {rows.size} regions"',
  '',
  '#eval show IO Unit from do','  checkGeometry'
].join('\n');
fs.writeFileSync(program,text.replace('#eval show IO Unit from do',code));
