// Extract the intermediate rational values using executable Lean, then
// turn them into independently checked witnesses for FastSixStages.verify_sound.
const fs=require('node:fs'), path=require('node:path');
const [folder,mode,valuesFile,dumpFile]=process.argv.slice(2);
const name=path.basename(folder), moduleName='Borcea.'+name;
const namespace='Borcea.LowDegreeCover.'+name;
const data=fs.readFileSync(path.join(folder,'Data.lean'),'utf8');
const sizes=[...data.matchAll(/def (part\d+) : Bank := fastCoverBank% \d+\r?\n((?:  "[^"]+"\r?\n)+)/g)].map(x=>({
  name:x[1],size:[...x[2].matchAll(/"([^"]+)"/g)].reduce((n,y)=>n+y[1].split(' ').length,0)
}));
const count=sizes.reduce((s,p)=>s+p.size,0);
const shared='import '+moduleName+'.Physical\nimport Borcea.FastSixStages\n\nnamespace '+namespace+
  '\nopen FastCover FastStages\n\nset_option maxRecDepth 32000\nset_option maxHeartbeats 0\n\n';
if(mode==='dump'){
  const s=shared+'#eval IO.FS.withFile '+JSON.stringify(valuesFile.replaceAll('\\','/'))+' .write fun f => do\n'+
    '  for i in [:'+count+'] do\n    let e := bank.get i\n    let h : Hint := ⟨e.hint⟩\n'+
    '    if h.rule = 11 || h.rule = 14 then\n      let v := values SixScalar.tables Degree6Ordinary.table h e.region.val\n'+
    '      f.putStrLn s!"{v.V},{v.J},{v.H},{v.D},{v.K}"\n    else f.putStrLn "-"\n\nend '+namespace+'\n';
  fs.writeFileSync(dumpFile,s);process.exit(0);
}
if(mode!=='emit')throw Error('Use dump or emit');
const rows=fs.readFileSync(valuesFile,'utf8').trim().split(/\r?\n/);
if(rows.length!==count)throw Error('Rational dump incomplete '+rows.length+' of '+count);
if(rows.some(s=>s!=='-'&&!/^-?\d+(?:\/\d+)?(?:,-?\d+(?:\/\d+)?){4}$/.test(s)))throw Error('Malformed rational');
let from=0,generated=[];
for(let p=0;p<sizes.length;p++){
  const entry=sizes[p],sub=rows.slice(from,from+entry.size);
  from+=entry.size;
  if(p%12===0)generated.push(shared);
  const i=generated.length-1;
  generated[i]+='private def values'+p+' : Certificates := fastSixValues%\n';
  for(let j=0;j<sub.length;j+=6)generated[i]+='  "'+sub.slice(j,j+6).join(' ')+'"\n';
  generated[i]+='\ntheorem '+entry.name+'_ok : '+entry.name+'.test leaf = true :=\n'+
    '  verify_sound SixScalar.tables Degree6Ordinary.table '+entry.name+' values'+p+' (by decide +kernel)\n\n';
}
for(let p=0;p<generated.length;p++){
  const f='Stage'+String(p).padStart(3,'0');
  fs.writeFileSync(path.join(folder,f+'.lean'),generated[p]+'end '+namespace+'\n');
}
const bank=fs.readFileSync(path.join(folder,'Bank.lean'),'utf8').replace(/\.Proof(\d+)\n/g,'.Stage$1\n');
fs.writeFileSync(path.join(folder,'StagedBank.lean'),bank);
const complete=fs.readFileSync(path.join(folder,'Complete.lean'),'utf8').replace('import '+moduleName+'.Bank','import '+moduleName+'.StagedBank');
fs.writeFileSync(path.join(folder,'CompleteStaged.lean'),complete);
console.log('Emitted '+count+' witness entries in '+generated.length+' modules');
