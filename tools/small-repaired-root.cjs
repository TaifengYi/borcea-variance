// Assemble the checked finite tiles into a single Lean kernel proposition at
// the normalized domain. Input trees already contain the packed table hints.
const fs=require('node:fs');
const path=require('node:path');
const [sourceDir,outputDir,nText='7',tableName='RepairedTables']=process.argv.slice(2);
const n=Number(nText), words=['','','','','','','','Seven','Eight','Nine','Ten'];
if(!words[n])throw new Error('Expected degree 7–10');
const deferred=process.env.BORCEA_SMALL_DEFERRED==='1';
const ordinary=deferred?'DeferredOrdinary'+n+'.table':'Degree'+n+'Ordinary.table';
const ordinaryModule=deferred?'Borcea.DeferredOrdinary'+n:'Borcea.Degree'+n+'Ordinary.Table';
const family=path.basename(outputDir), mod='Borcea.'+family;
const ns='Borcea.LowDegreeCover.'+family+(tableName==='RepairedTables'?'.Repaired':'');
const tiles=fs.readdirSync(sourceDir).filter(f=>/^Tile\d+\.lean$/.test(f)).sort();
const out=['import '+mod+'.'+tableName,'import Borcea.SmallFiniteChecks',
  'import Borcea.CriticalRayDegree'+words[n],'import '+ordinaryModule,'',
  'namespace '+ns,'open FiniteCells FiniteExclusions','set_option maxRecDepth 65536',''];
for(const file of tiles){
  const s=fs.readFileSync(path.join(sourceDir,file),'utf8');
  const tree=s.match(/private def tree\d+ : Tree := lowDegreeTree%\r?\n(?:  "[^"]+"\r?\n)+/);
  if(!tree)throw Error('Missing tree '+file);
  out.push(tree[0].trimEnd(),'');
}
const complete=fs.readFileSync(path.join(sourceDir,'Complete.lean'),'utf8');
for(const match of complete.matchAll(/^private theorem (join\d+) : .*? := SmallCovered.checkedJoin _ (\.\w+) (\w+) (\w+)/gm)){
  const [,id,axis,l,r]=match;
  out.push('private def '+id+' : Tree := .split '+axis+' '+l.replace('tile','tree')+' '+r.replace('tile','tree'));
}
const root=complete.match(/theorem covered : SmallCovered \d+ inner := (join\d+)/)[1];
const tbl='tables '+ordinary+' CriticalRayCertificate.Degree'+words[n]+'.lookup';
const leafCount=tiles.reduce((count,f)=>{
  const s=fs.readFileSync(path.join(sourceDir,f),'utf8');
  return count+[...s.matchAll(/"([0-9 arsm]+)"/g)].reduce((sum,m)=>
    sum+m[1].split(' ').filter(x=>/^\d+$/.test(x)).length,0);
},0);
out.push('','def root : Tree := '+root,'','def valid : Bool :=',
  '  checks (smallFiniteChecks '+tbl+') root inner',
  '','theorem degreeBound_of_valid (verified : valid = true) {p : ℝ} (hp : 17/10≤p) :',
  '    DegreeBound '+n+' p :=','  (SmallCovered.of_finiteChecks (by decide) (by decide)',
  '    '+tbl+' root inner verified).degreeBound',
  '    (by decide) (by decide) hp','','end '+ns,'');
fs.writeFileSync(path.join(outputDir,'RepairedCover.lean'),out.join('\n'));
fs.writeFileSync(path.join(outputDir,'RepairedPrecheck.lean'),
  'import '+mod+'.RepairedCover\n\nopen Borcea Borcea.LowDegreeCover Borcea.FiniteExclusions\n\n'+
  '/- Executable cross-check of the assembled '+leafCount+'-leaf root. -/\n'+
  '#eval do\n  unless '+ns+'.valid do\n'+
  '    let bad := remaining (smallFiniteChecks '+ns+'.tables '+ordinary+' '+
    'CriticalRayCertificate.Degree'+words[n]+'.lookup) '+ns+'.root inner\n'+
  '    for (h,b) in bad.take 20 do\n'+
  '      IO.println s!"{h.code} a {b.a.lo} {b.a.hi}, r {b.r.lo} {b.r.hi}, s {b.s.lo} {b.s.hi}, M {b.m.lo} {b.m.hi}"\n'+
  '    throw (IO.userError s!"Degree '+n+' cover rejected {bad.length} leaves")\n'+
  '  IO.println "Degree '+n+' root accepted ('+leafCount+' leaves)"\n');
