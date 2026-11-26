// Run from the Lake project root. Each finished block has its own Lake trace,
// so an interrupted replay resumes with the usual dependency checks.
const fs = require("node:fs"), path = require("node:path"), {spawn} = require("node:child_process");
const workers = Number(process.argv[2] ?? "3");
if (!Number.isSafeInteger(workers) || workers<1) throw Error("expected a positive worker count");
const folder = "QuarticGridCertificates", base = path.join("Borcea",folder);
const log = path.join(".lake","quartic-grid-replay");
fs.mkdirSync(log,{recursive:true});
const names=fs.readdirSync(base).filter(f=>/^Block\d+\.lean$/.test(f)).map(f=>f.slice(0,-5)).sort();
const pieces=fs.readdirSync(base).filter(f=>/^Piece[01]{3}\.lean$/.test(f)).map(f=>{
  const deps=[...fs.readFileSync(path.join(base,f),"utf8").matchAll(/^import Borcea\.QuarticGridCertificates\.(Block\d+)/gm)].map(m=>m[1]);
  return {name:f.slice(0,-5),deps,started:false};
});
const completed = new Set();
const timesFile=path.join(log,"progress.jsonl");
function build(name) {
  const start=Date.now(), stream=fs.openSync(path.join(log,name+".log"),"w");
  return new Promise((resolve,reject)=>{
    const child=spawn("lake",["-q","build","+Borcea."+folder+"."+name+":olean"],
      {stdio:["ignore",stream,stream],windowsHide:true});
    fs.closeSync(stream);
    child.on("error",reject);
    child.on("exit",code=>{
      const line=JSON.stringify({name,code,seconds:(Date.now()-start)/1000,time:new Date().toISOString()});
      fs.appendFileSync(timesFile,line+"\n");
      if(code!==0) reject(Error("Lake rejected "+name+". Inspect "+path.join(log,name+".log")));
      else {console.log(line);resolve();}
    });
  });
}
async function replay() {
  let next=0,stopped=false;
  async function worker() {
    while(!stopped && next<names.length) {
      const name=names[next++];
      try {
        await build(name);
        completed.add(name);
        for(const p of pieces) {
          if(!p.started && p.deps.every(d=>completed.has(d))) {
            p.started=true;
            await build(p.name);
          }
        }
      } catch(e) {stopped=true;throw e;}
    }
  }
  const results=await Promise.allSettled(Array.from({length:workers},worker));
  for(const r of results) if(r.status==="rejected") throw r.reason;
  await build("Complete");
}
replay().catch(e=>{console.error(e.message);process.exitCode=1});
