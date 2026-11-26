// Prove each integer mesh independently using only Init, with bounded memory.
const fs=require('node:fs'),path=require('node:path'),{spawnSync}=require('node:child_process');
const root=path.resolve('.lake/build/lib/lean');
const env={...process.env,LEAN_PATH:root};
for(const degree of process.argv.slice(2)){
  const index='Borcea/MiddleSums'+degree+'.lean';
  const parts=fs.readFileSync(index,'utf8').trim().split('\n').map(line=>line.trim().replace(/^import Borcea\./,''));
  for(const name of [...parts,'MiddleSums'+degree]){
    const src='Borcea/'+name+'.lean',out=path.join(root,'Borcea',name+'.olean');
    if(fs.existsSync(out)&&fs.statSync(src).mtimeMs<=fs.statSync(out).mtimeMs)continue;
    const log='.lake/'+name+'.log',fd=fs.openSync(log,'w'),start=Date.now();
    const r=spawnSync('lean',['--memory=600','-j2','-o',out,src],{env,stdio:['ignore',fd,fd]});
    fs.closeSync(fd);
    if(r.status!==0)throw Error(name+' failed: '+fs.readFileSync(log,'utf8').slice(-800));
    console.log(name,Math.round((Date.now()-start)/1000)+' seconds');
  }
}
