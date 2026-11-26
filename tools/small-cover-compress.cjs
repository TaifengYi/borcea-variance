// Enlarge the witnesses in a small-degree cover. The resulting region bank,
// and every reference in its coverage tree, are replayed by Lean.
const fs = require('node:fs');
const {makeProposer} = require('./low-degree-scalar.cjs');

const [prefix, source, destination] = process.argv.slice(2);
const pack = JSON.parse(fs.readFileSync(source, 'utf8'));
const n = pack.degree;
if (!pack.tree || !destination || n < 7 || n > 23)
  throw new Error('Expected a degree 7–23 repair tree and an output file');
process.env.BORCEA_PANEL_EXTRAS ??= 'ge3';
const {proposal} = makeProposer(prefix, n, {geometric: true, allowFallback: true});
const domain = [0, 5, 0, 1, 0, 1, 0, 1];
const bounds = fs.readFileSync(prefix+'.rows', 'utf8').trim().split(/\r?\n/).map(line => {
  const [, kind, i, j] = line.split(',');
  const scale = ['d','D','o'].includes(kind) ? 64 : 128;
  return [Number(i)/scale, Number(j)/scale];
});
const volume = b => (b[1]-b[0])*(b[3]-b[2])*(b[5]-b[4])*(b[7]-b[6]);
const contains = (b,t) => b[0]>=t[0] && b[1]<=t[1] && b[2]>=t[2] && b[3]<=t[3] &&
  b[4]>=t[4] && b[5]<=t[5] && b[6]>=t[6] && b[7]<=t[7];
const halves = (b,d) => {
  const l=b.slice(),r=b.slice(),j=d*2;
  l[j+1]=r[j]=(b[j]+b[j+1])/2;
  return [l,r];
};
const nodes=[];
for (const t of pack.tree) {
  if (typeof t==='number') nodes.push({source:t});
  else {const r=nodes.pop(),l=nodes.pop();nodes.push({d:'arsm'.indexOf(t),l,r});}
}
if(nodes.length!==1)throw new Error('Malformed source tree');
const root=nodes[0], leaves=[];
function visit(t,b) {
  if(t.source!==undefined){t.b=b;leaves.push(t);return;}
  const [l,r]=halves(b,t.d);visit(t.l,l);visit(t.r,r);
}
visit(root,domain);
const energyMasses=[...new Set(leaves.map(e=>e.b[6]))].sort((a,b)=>a-b);
function supportedMass(x) {
  let l=0,r=energyMasses.length-1;
  while(l<r){const j=(l+r+1)>>1;if(energyMasses[j]<=x)l=j;else r=j-1;}
  return energyMasses[l];
}
const regions=[], values=[];
const orderings=[[6,7,5,4,3,2,1,0],[0,1,2,3,4,5,6,7]];

// A spatial index of one representative point of each source box limits
// containment searches. The final exact coverage test is independent of it.
function indexNode(entries) {
  const b=domain.map((_,j)=>j%2 ? -Infinity : Infinity);
  for(const e of entries)for(let j=0;j<8;j++)b[j]=j%2?Math.max(b[j],e.b[j]):Math.min(b[j],e.b[j]);
  if(entries.length<=32)return {b,entries,live:entries.length};
  const weights=[.25,2,2,1].map((w,d)=>w*(b[2*d+1]-b[2*d]));
  const j=2*weights.indexOf(Math.max(...weights));
  entries.sort((a,b)=>a.b[j]+a.b[j+1]-b.b[j]-b.b[j+1]);
  const m=entries.length>>1;
  return {b,l:indexNode(entries.slice(0,m)),r:indexNode(entries.slice(m)),live:entries.length};
}
const index=indexNode([...leaves]);
function assign(node,b,id) {
  if(!node.live)return 0;
  for(let j=0;j<8;j+=2)if(b[j]>node.b[j+1] || b[j+1]<node.b[j])return 0;
  let count=0;
  if(node.entries) {
    for(const e of node.entries)if(e.id===undefined && contains(e.b,b)){e.id=id;count++;}
  } else count=assign(node.l,b,id)+assign(node.r,b,id);
  node.live-=count;return count;
}
let failures=0;
for(const t of leaves.sort((a,b)=>volume(b.b)-volume(a.b))) {
  if(t.id!==undefined)continue;
  const original=pack.leaves[t.source],ids=[...new Set(original.path.map(x=>Math.floor(x/2)))];
  function check(b) {
    if(original.code===16 && !(b[0]>0 && b[2]>0 && b[1]*b[3]<=1))return;
    if(original.code===17 && !((n-1)*pack.U0>b[0]*b[0]))return;
    const available=ids.filter(i=>bounds[i][0]<=b[0] && b[1]<=bounds[i][1]);
    const conservative=b.slice();
    if(original.code!==22)conservative[6]=supportedMass(b[6]);
    const p=proposal(original.code,conservative,available);
    if(p.code===14 && p.panels>original.panels)return;
    if(p.code===23 ? p.margin>=0 : p.margin>1e-9)
      return {...p,mass:conservative[6]};
  }
  let best=t.b, bestValue=check(best);
  if(bestValue) {
    for(const order of orderings) {
      const c=t.b.slice();
      let value=bestValue;
      for(const j of order) {
        const home=c[j], bound=domain[j], sign=j%2 ? 1 : -1;
        if(home===bound)continue;
        c[j]=bound;
        let p=check(c);
        if(p){value=p;continue;}
        const step=(j<2 ? 5 : 1)/4096;
        let lo=0,hi=Math.floor(Math.abs(bound-home)/step);
        while(lo<hi) {
          const k=Math.ceil((lo+hi)/2);c[j]=home+sign*k*step;p=check(c);
          if(p){lo=k;value=p;}else hi=k-1;
        }
        c[j]=home+sign*Math.max(0,lo-1)*step;
      }
      if(volume(c)>volume(best)){const p=check(c);if(p){best=c;bestValue=p;}}
    }
  } else {failures++;bestValue=original;}
  const id=regions.length;
  if(!assign(index,best,id))throw new Error('No source cell accepted');
  regions.push(best);values.push(bestValue);
  if(regions.length%2000===0)console.log(n,regions.length,'regions;',index.live,'leaves left');
}
function reduce(t,b) {
  if(t.id!==undefined)return t.id;
  const [l,r]=halves(b,t.d),L=reduce(t.l,l),R=reduce(t.r,r);
  if(typeof L==='number' && contains(b,regions[L]))return L;
  if(typeof R==='number' && contains(b,regions[R]))return R;
  return [t.d,L,R];
}
const tree=reduce(root,domain);
fs.writeFileSync(destination,JSON.stringify({degree:n,scale:pack.scale,U0:pack.U0,logN:pack.logN,
  regions,leaves:values,coverage:tree}));
console.log({degree:n,regions:regions.length,originalFallbacks:failures});
