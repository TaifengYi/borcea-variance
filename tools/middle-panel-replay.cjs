// Directly reuse the local dependency build; Lake can try to update package checkouts.
// Usage: node tools/middle-panel-replay.cjs precheck|kernel 24 25 ... 37
const fs = require('node:fs');
const path = require('node:path');
const {spawnSync} = require('node:child_process');
const [mode,...degrees] = process.argv.slice(2);
if(!['precheck','precheck-original','kernel','supports','geometry','audit'].includes(mode)||degrees.some(x=>!/^([23][0-9])$/.test(x))) {
  throw Error('Usage: middle-panel-replay.cjs precheck|precheck-original|kernel|supports|geometry|audit [DEGREES]');
}
const root=path.resolve('.lake/build/lib/lean');
const packages=fs.readdirSync('.lake/packages').map(p=>path.resolve('.lake/packages',p,'.lake/build/lib/lean')).filter(p=>fs.existsSync(p));
const env={...process.env,LEAN_PATH:[root,...packages].join(path.delimiter)};
function compile(source,output,log) {
  const fd=fs.openSync(log,'w');
  const result=spawnSync('lean',['--memory=2500','-j1',...(output?['-o',output]:[]),source],{env,stdio:['ignore',fd,fd]});
  fs.closeSync(fd);
  if(result.error||result.status!==0)throw Error('Lean failed for '+source+'\n'+fs.readFileSync(log,'utf8').slice(-1000));
  return fs.readFileSync(log,'utf8');
}
for(const [k,module] of ['MiddlePanelChecker','MiddlePanelSlabs','MiddlePanelTables','MiddlePanelSyntax'].entries()){
  const source='Borcea/'+module+'.lean',output=path.join(root,'Borcea',module+'.olean');
  if(!fs.existsSync(output)||fs.statSync(source).mtimeMs>fs.statSync(output).mtimeMs)
    compile(source,output,'.lake/'+module+'.log');
}
if(mode==='precheck'||mode==='precheck-original'){
  const archive=mode==='precheck-original',stem=archive?'MiddleOriginal':'MiddleRuntime';
  if(archive){
    const bank=JSON.parse(require('node:zlib').gunzipSync(fs.readFileSync('certificates/middle-panels-24-37.json.gz')));
    if(!degrees.length)degrees.push(...Object.keys(bank));
    for(const n of degrees)fs.writeFileSync('.lake/'+stem+n+'.txt',bank[n]);
  }
  const log='.lake/'+stem+'Check.log', fd=fs.openSync(log,'w');
  const result=spawnSync('lean',['--memory=2500','-j1','--run','tools/middle-panel-precheck.lean',
    ...degrees.map(n=>'.lake/'+stem+n+'.txt')],{env,stdio:['ignore',fd,fd]});
  fs.closeSync(fd);
  const text=fs.readFileSync(log,'utf8');
  console.log(text.trim());
  if(result.status!==0||/bad box|invalid |geometry false|guards false|failed [1-9]/.test(text)||
    (text.match(/failed 0, geometry true, guards true/g)||[]).length!==6*degrees.length)process.exitCode=1;
}else if(mode==='audit'){
  const module='MiddlePanelsRange';
  compile('Borcea/'+module+'.lean',path.join(root,'Borcea',module+'.olean'),'.lake/'+module+'.log');
  const file='.lake/MiddleRangeAxioms.lean', theorem='Borcea.LowDegreeCover.MiddlePanels.degreeBound_range';
  fs.writeFileSync(file,'import Borcea.MiddlePanelsRange\n#check @'+theorem+'\n#print axioms '+theorem+'\n');
  const audit=compile(file,null,'.lake/MiddleRangeAxioms.log');
  console.log(audit.trim());
  const list=audit.match(/depends on axioms:\s*\[([^\]]*)\]/);
  const standard=new Set(['propext','Classical.choice','Quot.sound']);
  const names=list?list[1].split(',').map(s=>s.trim()).filter(Boolean):[];
  const reported=Boolean(list)||audit.includes('does not depend on any axioms');
  if(!reported||names.some(name=>!standard.has(name)))process.exitCode=1;
}else for(const degree of degrees){
  const group='MiddlePanels'+degree,folder=path.join(root,'Borcea',group),start=Date.now();
  fs.mkdirSync(folder,{recursive:true});
  const foundation=Number(degree)<37?['SupportChecked']:['SupportData','SupportChecked'];
  const parts=mode==='supports'?foundation:mode==='geometry'?[...foundation,'Stage0','Coverage0']:
    [...foundation,'Stage0','Coverage0','Arithmetic0','Proof0',
      ...(fs.existsSync('Borcea/'+group+'/Remaining.lean')?['Remaining']:[]),'Complete'];
  for(const part of parts){
    const source='Borcea/'+group+'/'+part+'.lean',output=path.join(folder,part+'.olean');
    if(fs.existsSync(output)&&fs.statSync(source).mtimeMs<=fs.statSync(output).mtimeMs)continue;
    console.log(degree,'checking',part);
    compile(source,output,'.lake/MiddleKernel'+degree+part+'.log');
  }
  console.log(degree,mode+'-complete',Math.round((Date.now()-start)/1000)+'s');
}
