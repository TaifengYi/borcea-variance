// Replay several already generated proof modules in order, preserving the
// first failure and writing a per-module log and a completion journal.
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const {spawnSync}=require('node:child_process');
const [family,prefix,firstText,lastText,stepText='1']=process.argv.slice(2);
const first=Number(firstText),last=Number(lastText),step=Number(stepText);
if(!/^Fast[A-Za-z]+$/.test(family)||!/^\w+$/.test(prefix)||![first,last,step].every(Number.isInteger)||step<1)throw Error('Supply a family, module prefix and range');
const root=path.join('Borcea',family),lib=path.join('.lake','build','lib','lean','Borcea',family);
const dir=path.join('.lake','fast-replays',family);
fs.mkdirSync(dir,{recursive:true});
const pause=ms=>new Promise(done=>setTimeout(done,ms));
async function run(){
  for(let i=first;i<=last;i+=step){
    const module=prefix+String(i).padStart(3,'0'),src=path.join(root,module+'.lean'),out=path.join(lib,module+'.olean');
    if(fs.existsSync(out)&&fs.statSync(out).mtimeMs>=fs.statSync(src).mtimeMs)continue;
    while(os.freemem()<4*2**30)await pause(3000);
    const start=Date.now(),file=path.join(dir,module+'.log'),fd=fs.openSync(file,'w');
    const p=spawnSync('lake',['env','lean','-j','1','-o',out,src],{stdio:['ignore',fd,fd],windowsHide:true});
    fs.closeSync(fd);
    const result={module,status:p.status,seconds:(Date.now()-start)/1000,at:new Date().toISOString()};
    fs.appendFileSync(path.join(dir,'progress.jsonl'),JSON.stringify(result)+'\n');
    console.log(JSON.stringify(result));
    if(p.status!==0){console.error(fs.readFileSync(file,'utf8').slice(-5000));process.exitCode=1;return;}
  }
}
run().catch(e=>{console.error(e);process.exitCode=1;});
