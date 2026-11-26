// Select source row IDs for the real-mean/log refinement. All values here are
// proposals. The Lean checker validates each selected row against its own cell.
const fs = require('node:fs');
const {decode} = require('./low-degree-cover.cjs');
const scale = 2**36;
const up = x => Math.ceil((x+2e-10)*scale)/scale;
const down = x => Math.floor((x-2e-10)*scale)/scale;
const caps = [0,0,0,0,0,118240,123717,128506,132740,136528,139953,143077,145950,148609,
  151085,153402,155581,157637,159584,161433,163195,164878,166489,168034];
function supportPicker(prefix,n,options={}) {
  const m=n-1, t=11/7, s=41/25, logN=down(Math.log(n));
  const rows = fs.readFileSync(prefix+'.rows','utf8').trim().split('\n').filter(Boolean).map(line=>{
    const [id,kind,i,j,C,c,k,L,ell] = line.trim().split(',');
    return {id:+id,kind,i:+i,j:+j,C:+C,c:+c,k:+k,L:+L,ell:+ell};
  });
  const slabMemo = new Map();
  const raw = caps[n]/1e5;
  const primary = up(1-22/49*down(n**(-3/11))/m);
  const secondary = up(101/100-328/625*down(n**(-63/275))/m);
  function slab(low) {
    if(low===0)return raw;
    if(slabMemo.has(low))return slabMemo.get(low);
    let x=1.25;
    while(x<n && x*Math.exp(1-x)>=low*low)x+=.25;
    x=Math.min(x,n);
    const a=2/t-1;
    const U=Math.min(raw,up(1+t*(x*(x**a-1)-a*(x-1))/(x-1-Math.log(x))*Math.log(1/low)/n));
    slabMemo.set(low,U);
    return U;
  }
  return function pick(byte,box,ids) {
    const [al,ah,rl,rh,sl,sh,ml]=box,U=slab(ml),tm=1-m*(1-sl);
    const V=Math.min(U*(m-1)/m,tm>0?1+(1-sl)/tm-al*al:Infinity);
    const q = ids.map(i=>rows[i]);
    const power=e=>al===0?0:Math.max(0,down(al**e));
    const Y=n/m*(U+ah*ah), base=up(up(Math.log(up(Y)))/2-logN/m);
    let J=base, R=-Infinity;
    if(options.geometric && ah>0) {
      const geom=Math.max(al*al+rl*rl-Math.max(0,ah*ah+V-1)*(1-sl),
        1+al*al*rl*rl-V*(sh-rl*rl));
      if(geom>0)R=down(geom/(2*ah));
      if(tm>0)R=Math.max(R,down(al-(1-sl)/Math.sqrt(tm)));
    }
    const path = [];
    function ord(list, W, phase) {
      let best=J, id=-1;
      for(const r of list){
        const alt=r.kind==='T', e=alt?s:t;
        const val=up(Math.ceil(r.C*1e10)/1e10+r.c*ah/m+r.k*rh/2+
          r.L*(n*(alt?1.01:1)-power(e))/m+r.ell*W-logN/m);
        if(val<best){best=val;id=r.id;}
      }
      if(id>=0){J=best;path.push([phase,id]);}
    }
    function crit() {
      const L=down(al-(ah*ah+V-1)/12-11*J/6);
      let best=Math.max(R,L), id=-1;
      for(const r of q){
        if(r.kind!=='d' && r.kind!=='D')continue;
        const val=down(r.C+Math.min(r.c*al,r.c*ah)+Math.min(r.k*sl,r.k*sh)-
          r.L*(r.kind==='D'?secondary:primary)-r.ell*J);
        if(val>best){best=val;id=r.id;}
      }
      R=best;
      if(id>=0)path.push(['d',id]);
    }
    ord(q.filter(r=>r.kind==='o'||r.kind==='l'),0,'o');
    crit();
    for(let j=0;j<2;j++){
      const W=up((sh-m/4*(2*Math.max(0,R)**2-rh*rh))/3);
      const count=path.length;
      ord(q.filter(r=>r.kind==='t'||r.kind==='T'),W,'t');
      if(path.length===count)break;
      crit();
    }
    return {base,U,V,J,R,path};
  };
}
const degreeCap=n=>caps[n]/1e5;
module.exports={supportPicker,degreeCap};
if(require.main===module){
  const [prefix,degree,output]=process.argv.slice(2), n=Number(degree);
  const pick=supportPicker(prefix,n), uses={}, sets=new Map(), caps={};
  const used=new Set(), codes=[];
  let floorFailures=0, minMargin=Infinity;
  decode(prefix,(byte,box,ids)=>{
    const code=byte%32;
    const full=pick(byte,box,ids);
    if(code===7||code===8){
      const delta=full.R-box[3];
      minMargin=Math.min(minMargin,delta);
      if(!(delta>0))floorFailures++;
    }
    const path=[3,7,8,9,11,13,14,16,20].includes(code)?full.path:[];
    path.forEach(([k,id])=>{used.add(id);uses[k]=(uses[k]||0)+1;});
    caps[path.length]=(caps[path.length]||0)+1;
    const key=JSON.stringify(path);
    if(!sets.has(key))sets.set(key,sets.size);
    codes.push(sets.get(key));
  });
  if(output)fs.writeFileSync(output,JSON.stringify({n,paths:[...sets.keys()].map(JSON.parse),codes}));
  console.log(JSON.stringify({n,leaves:codes.length,rowIds:used.size,paths:sets.size,uses,depth:caps,floorFailures,minMargin}));
}
