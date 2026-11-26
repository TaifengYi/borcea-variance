const fs=require('node:fs');
const path=require('node:path');
const os=require('node:os');
const {spawnSync}=require('node:child_process');
const start=Number(process.argv[2]??24), end=Number(process.argv[3]??0);
if(!Number.isInteger(start)||!Number.isInteger(end)||end<0||start<end||start>52)
  throw Error('Expected a descending interval of sextic certificate groups');
const cwd=path.resolve(__dirname,'..'), output=path.join(cwd,'.lake/build/lib/lean/Borcea/SixScalar');
const report=path.join(cwd,'.lake/six-scalar-replay');
function wait(ms){return new Promise(r=>setTimeout(r,ms));}
async function replay(){
  for(let i=start;i>=end;i--){
    const name='Group'+String(i).padStart(3,'0'), dst=path.join(output,name+'.olean');
    const front=fs.readdirSync(output).filter(n=>/^Group\d+\.olean$/.test(n)).map(n=>Number(n.slice(5,8)));
    let first=0;while(front.includes(first))first++;
    if(i<=first)return;
    if(fs.existsSync(dst))continue;
    while(os.freemem()/2**30<6)await wait(10000);
    const log=fs.openSync(path.join(report,'reverse-'+name+'.log'),'w');
    const began=Date.now();
    const run=spawnSync('lake',['env','lean','-j','1','-o',dst,'Borcea/SixScalar/'+name+'.lean'],
      {cwd,windowsHide:true,stdio:['ignore',log,log]});
    fs.closeSync(log);
    const result={name,exit:run.status,seconds:(Date.now()-began)/1000,time:new Date().toISOString()};
    fs.appendFileSync(path.join(report,'reverse-progress.jsonl'),JSON.stringify(result)+'\n');
    if(run.status!==0)throw Error('Kernel rejected '+name+'; see its reverse replay log');
  }
}
replay().catch(e=>{console.error(e);process.exitCode=1});
