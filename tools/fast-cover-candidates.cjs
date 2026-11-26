// Propose reusable enlarged regions for the generated quintic and sextic trees.
// Region exclusions and the subdivision-to-region inclusions are checked in Lean.
const fs = require('node:fs');
const path = require('node:path');
const {sexticMesh} = require('./sextic-quadrature.cjs');
const n = Number(process.argv[2] || 5), m = n - 1;
const directory = path.join('Borcea', n === 5 ? 'FiveScalar' : 'SixScalar');
const ordinary = path.join('Borcea', n === 5 ? 'Degree5Local' : 'Degree6Ordinary');
const output = process.argv[3];
if (!output || ![5, 6].includes(n)) throw Error('Use degree 5 or 6 and an output JSON file');
const num = v => {const [a,b=1] = v.replace(/[()]/g,'').split('/').map(Number); return a/b;};
const read = (dir,file) => fs.readFileSync(path.join(dir,file),'utf8');
const lookup = {energy:[],log:[],power:[]}, profiles = [];
for(const file of fs.readdirSync(directory).filter(f=>/^(Energy|Power|Log)\d+\.lean$/.test(f))) {
  for(const row of read(directory,file).matchAll(/def (energy|power|log)(\d+) : [^\n]*? := ⟨([^,]+),([^,]+),/g))
    lookup[row[1]][+row[2]] = [num(row[3]),num(row[4])];
}
for(const file of fs.readdirSync(ordinary).filter(f=>/^Part\d+\.lean$/.test(f))) {
  for(const e of read(ordinary,file).matchAll(/private def p(\d+) : TraceProfile := ⟨⟨\d+, \d+, (.*?), (.*?), (.*?), (.*?), ⟨(.*?), (.*?)⟩⟩, (.*?), (.*?), (.*?)⟩/g))
    profiles[+e[1]]=e.slice(2).map(num);
}
const base = [0,5,0,1,0,1,0,1];
const leaves = [], tiles = [];
for (const file of fs.readdirSync(directory).filter(f=>/^Block\d+\.lean$/.test(f)).sort()) {
  const s=read(directory,file), value=s.match(/theorem tile(\d+) : (?:DegreeCovered \d+|Covered) ⟨(.*?)⟩ :=/);
  const b=[...value[2].matchAll(/⟨(.*?),(.*?)⟩/g)].flatMap(e=>e.slice(1).map(num));
  const stack=[];
  for(const line of s.matchAll(/"([a-z0-9 ]+)"/g)) for(const t of line[1].split(' ')) {
    const axis='arsm'.indexOf(t);
    if(axis<0) stack.push({hint:+t});
    else {const right=stack.pop(),left=stack.pop();stack.push({axis,left,right});}
  }
  function walk(node,b) {
    if(node.hint!==undefined){node.index=leaves.length;leaves.push({hint:node.hint,b,index:node.index});}
    else {const a=2*node.axis,l=[...b],r=[...b];l[a+1]=r[a]=(b[a]+b[a+1])/2;walk(node.left,l);walk(node.right,r);}
  }
  if(stack.length!==1 || b.length!==8) throw Error('Invalid block '+file);
  walk(stack[0],b);tiles.push({id:+value[1],b,tree:stack[0]});
}
const floorLog=n===5?1.6094379123:num(read(directory,'Tables.lean').match(/powerLookup,([^,]+),by/)[1]);
const choose=(a,b)=>{let v=1;for(let i=1;i<=b;i++)v=v*(a-b+i)/i;return v;};
const beta=(k,t,d)=>{let s=0;for(let i=0;i<=t;i++)s+=choose(k+i,k)*d**i;return s;};
const upper=x=>Math.sqrt(Math.max(0,x))+2**-39;
const eps=1e-9;
function test(hint,b) {
  const [al,ah,rl,rh,sl,sh,ml,mh]=b,code=hint%32;
  const u=n===5?Math.floor(hint/32)%128:Math.floor(hint/4096)%1024;
  const sId=n===5?Math.floor(hint/4096)%128:Math.floor(hint/4194304)%1024;
  const link=Math.floor(hint/(n===5?524288:4294967296)),[mass,U]=lookup.energy[u];
  if(mass>ml) return false;
  const tm=1-m*(1-sl),rad=1+(1-sl)/tm-al*al;
  const V=tm>0?Math.min((m-1)*U/m,rad):(m-1)*U/m;
  const Y=n/m*(U+ah*ah);
  let J;
  if (link%2) {
    const id=Math.floor(link/(n===5?512:2048)),row=profiles[id];
    if(!row) throw Error('Missing support '+id);
    const [k,c,L,C,lo,hi,ell]=row,[x,p]=lookup.power[Math.floor(link/2)%(n===5?256:1024)];
    if(x>al||lo>al||hi<ah||ell!==0) return false;
    J=C+c*ah/m+k*rh/2+L*(n-p)/m-floorLog/m;
  } else {
    const [x,v]=lookup.log[link/2];
    if(Y>x+1e-14 || Y<=0) return false;
    J=v/2-floorLog/m;
  }
  const gap=v=>Math.max(rl*rl-sh,1-sh*(ah*ah+v),Math.max(0,al-rh,rl-ah)**2-(ah*ah+v-1)*(1-sl),Math.max(0,1-ah*rh,al*rl-1)**2-v*(sh-rl*rl));
  if(code===1) return al*al-m*U>eps||(V>=0&&gap(V)>eps);
  if(code===2) return Math.max(1-ah*ah-V,1-sh*(ah*ah+V))>eps;
  if(code===3) {const [x,v]=lookup.log[sId];return J < -eps || sh<=x && 2*J+v < -eps;}
  if(code===4||code===5) return V>=0&&gap(V)>eps;
  if(code===15) return tm>0&&(rad < -eps || gap(rad)>eps);
  if(code===23) return rl>=.99999;
  const R=al-(ah*ah+V-1)/12-11*J/6;
  if(code===7) return R-rh>eps;
  const vv=sh-rl*rl,H=Math.max(rl*rl+Math.min((1-V)*(1-sh),(1-V)*(1-sl)),1-(ah*ah+V)*vv,2*Math.min(al*R,ah*R)-ah*ah*sh);
  if(code===13){const x=(Math.floor(hint/32)%128)/64;return H*x+al*al*sl*x*(1-x)-1>eps;}
  if(code===14) {
    const N=Math.floor(hint/32)%128;
    const minimum=sexticMesh(b,V,H,eps);
    return minimum>0 && minimum<=N;
  }
  const d=upper(Math.min(V*vv,1-H-al*al*Math.max(0,sl-rh*rh))),core=mh*rh*upper(sh)**m;
  let sum=0,tail=0;
  for(let k=2;k<=m;k++) {
    const term=upper(ah*ah*vv*(k-1)/(m-1))**k*beta(k,m-k,d);
    sum+=term;if(k>=3)tail+=term;
  }
  if(code===11) return core+d**n+ah*rh*sum<1-eps;
  if(code!==16) return false;
  const hw=ah*rh;
  if(!(rl>0&&al>0&&hw<=1))return false;
  const minReal=Math.max(-1,m*rl-m+1,(m*m*rl*rl+Math.max(0,tm)-(m-1)**2)/(2*m*rl));
  const L2=m/2*(sl-rh*rh-2*Math.min((m-1)*(1-rl)**2,(1-rl)*(rh-minReal)));
  const h=H+al*al*sl;
  if(h<eps||L2<eps)return false;
  const ip=(k,t,v)=>beta(k,t,v)/((k+t+1)*choose(k+t,k));
  const K=n*al*rl*ip(2,m-2,1-hw),err=n*hw*upper(2*(1-h/(2*hw)))*(3*ip(2,m-2,d)+(m-2)*hw*ip(3,m-3,d));
  return core+d**n+ah*ah*m/2*vv*err+hw*tail-al*al*K*L2<1-eps;
}
const inside=(a,b)=>a[0]>=b[0]&&a[1]<=b[1]&&a[2]>=b[2]&&a[3]<=b[3]&&a[4]>=b[4]&&a[5]<=b[5]&&a[6]>=b[6]&&a[7]<=b[7];
const quant=65536;
const regular=[0,1,2,3,4,5,6,7],orders=[[6,7,0,1,2,3,4,5],[1,0,5,4,3,2,7,6],[2,3,4,5,6,7,0,1]];
function enlarge(item,order) {
  const b=[...item.b],h=item.hint;
  for (const e of order) {
    if(b[e]===base[e]) continue;
    const orig=b[e], s=e%2?1:-1, grid=(e<2?5:1)/quant;
    let l=0,r=Math.floor(Math.abs(base[e]-orig)/grid);
    b[e]=base[e];
    if(test(h,b))continue;
    while(l<r) {
      const i=Math.ceil((l+r)/2);
      b[e]=orig+s*grid*i;
      if(test(h,b))l=i;else r=i-1;
    }
    // Stay a grid step inside a proposed strict threshold.
    b[e]=orig+s*grid*Math.max(0,l-1);
  }
  return b;
}
const regions=[], map=[];
const volume=b=>(b[1]-b[0])*(b[3]-b[2])*(b[5]-b[4])*(b[7]-b[6]);
let mismatch=0;
// Larger original boxes first. A successful region can discharge many smaller tiles.
for (const leaf of [...leaves].sort((x,y)=>volume(y.b)-volume(x.b))) {
  let j=regions.findIndex(r=>inside(leaf.b,r.b));
  if (j<0) {
    let b=leaf.b;
    if(test(leaf.hint,b)){
      for(const order of orders){const cand=enlarge(leaf,order);if(volume(cand)>volume(b))b=cand;}
    } else mismatch++;
    j=regions.length;regions.push({b,hint:leaf.hint,original:leaf.b});
  }
  map[leaf.index]=j;
}
function reduce(t,b) {
  if(t.hint!==undefined)return map[t.index];
  const a=2*t.axis,l=[...b],r=[...b];l[a+1]=r[a]=(b[a]+b[a+1])/2;
  const L=reduce(t.left,l),R=reduce(t.right,r);
  if(typeof L==='number'&&inside(b,regions[L].b))return L;
  if(typeof R==='number'&&inside(b,regions[R].b))return R;
  return [t.axis,L,R];
}
const compact=tiles.map(t=>({id:t.id,b:t.b,tree:reduce(t.tree,t.b)}));
fs.writeFileSync(output,JSON.stringify({n,regions,tiles:compact}));
console.log(JSON.stringify({n,leaves:leaves.length,regions:regions.length,mismatch}));
