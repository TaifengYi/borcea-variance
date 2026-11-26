// Replay shared numeric tables before the individual quintic subtrees. A single
// Lake invocation handles a bounded batch, so each dependency scan serves all
// the jobs in that batch. Lake checks existing traces when a run resumes.
const fs=require('node:fs');
const path=require('node:path');
const {spawn}=require('node:child_process');
const workers=Number(process.argv[2]??2);
if(!Number.isInteger(workers)||workers<1||workers>16)throw new Error('Expected a bounded parallelism');
const family=process.argv.includes('--six')?'SixScalar':'FiveScalar';
const directory=path.join('Borcea',family), report=path.join('.lake',family==='FiveScalar'?'five-scalar-replay':'six-scalar-replay');
fs.mkdirSync(report,{recursive:true});
const names=fs.readdirSync(directory).filter(f=>f.endsWith('.lean')).map(f=>f.slice(0,-5)).sort();
const tableNames=names.filter(f=>/^(Energy|Log|Power)\d+$/.test(f));
const blockNames=names.filter(f=>process.argv.includes('--grouped')?/^Group\d+$/.test(f):/^Block\d+$/.test(f));
function build(group) {
  const log=path.join(report,group[0]+'-'+group[group.length-1]+'.log');
  return new Promise((resolve,reject)=>{
    const fd=fs.openSync(log,'w'),start=Date.now();
    const p=spawn('lake',['-q','build',...group.map(n=>'+Borcea.'+family+'.'+n+':olean')],
      {stdio:['ignore',fd,fd],windowsHide:true});
    fs.closeSync(fd);
    p.on('error',reject);
    p.on('exit',code=>{
      const progress={group,code,seconds:(Date.now()-start)/1000,time:new Date().toISOString()};
      fs.appendFileSync(path.join(report,'progress.jsonl'),JSON.stringify(progress)+'\n');
      if(code===0)resolve();else reject(new Error('Lake rejected '+group.join(',')+'; see '+log));
    });
  });
}
async function stage(items){
  let i=0;
  while(i<items.length){
    const limitFile=path.join(report,'workers.txt');
    const limit=fs.existsSync(limitFile)?Number(fs.readFileSync(limitFile,'utf8').trim()):workers;
    if(!Number.isInteger(limit)||limit<1||limit>16)throw new Error('Invalid worker limit');
    const count=Math.min(workers,limit,items.length-i);
    await build(items.slice(i,i+count));
    i+=count;
  }
}
async function replay(){
  if(!process.argv.includes('--blocks')){
    if(process.argv.includes('--packed-tables')){
      await build(['PackedTables']);
    }else{
      await stage(tableNames);
      await stage(['EnergyLookup','LogLookup','PowerLookup']);
      await build(['Tables']);
    }
    if(process.argv.includes('--tables'))return;
  }
  await stage(blockNames);
  await build([process.argv.includes('--grouped')?'CompleteGrouped':'Complete']);
}
replay().catch(e=>{console.error(e.message);process.exitCode=1;});
