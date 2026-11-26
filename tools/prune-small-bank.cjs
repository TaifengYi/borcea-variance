// Choose a covering subset of a previously generated, overlapping region bank.
// The resulting dyadic tree and every retained inequality are checked by Lean.
const fs = require('node:fs');
const [input, output] = process.argv.slice(2);
if (!input || !output || input === output) throw Error('Expected distinct input and output registers');
const pack = JSON.parse(fs.readFileSync(input, 'utf8'));
const {regions, leaves, coverage} = pack;
if (!coverage || !regions || leaves.length !== regions.length) throw Error('Invalid region bank');
const cells = [];
function collect(t, b) {
  if (typeof t === 'number') { cells.push(b); return; }
  const j = 2*t[0], mid = (b[j]+b[j+1])/2, left=b.slice(), right=b.slice();
  left[j+1] = right[j] = mid;
  collect(t[1],left); collect(t[2],right);
}
collect(coverage,[0,5,0,1,0,1,0,1]);
function index(ids) {
  const box=[Infinity,-Infinity,Infinity,-Infinity,Infinity,-Infinity,Infinity,-Infinity];
  for (const i of ids) for(let j=0;j<8;j+=2) {
    box[j]=Math.min(box[j],cells[i][j]); box[j+1]=Math.max(box[j+1],cells[i][j+1]);
  }
  if(ids.length<=16) return {box,ids};
  const extent=[0,2,4,6].map(j=>(box[j+1]-box[j])/(j===0?5:1));
  const j=2*extent.indexOf(Math.max(...extent));
  ids.sort((a,b)=>cells[a][j]+cells[a][j+1]-cells[b][j]-cells[b][j+1]);
  const half=ids.length>>1;
  return {box,left:index(ids.slice(0,half)),right:index(ids.slice(half))};
}
function included(a,b) {
  for(let j=0;j<8;j+=2) if(a[j]<b[j] || a[j+1]>b[j+1]) return false;
  return true;
}
function intersecting(node,region,into) {
  for(let j=0;j<8;j+=2) if(node.box[j]>=region[j+1] || node.box[j+1]<=region[j]) return;
  if(node.ids) { for(const i of node.ids) if(included(cells[i],region)) into.push(i); }
  else { intersecting(node.left,region,into); intersecting(node.right,region,into); }
}
const all=index(cells.map((_,i)=>i));
const choices=cells.map(()=>[]);
const hits=regions.map((region,r)=>{
  const found=[]; intersecting(all,region,found);
  for(const i of found) choices[i].push(r);
  return found;
});
const needed=hits.map(a=>a.length), picked=new Set(), owner=new Int32Array(cells.length).fill(-1);
let open=cells.length;
function pick(r) {
  if(picked.has(r)) return;
  picked.add(r);
  for(const i of hits[r]) if(owner[i]<0) {
    owner[i]=r; open--;
    for(const k of choices[i]) needed[k]--;
  }
}
for(const xs of choices) {
  if(!xs.length) throw Error('Original bank misses a dyadic cell');
  if(xs.length===1) pick(xs[0]);
}
const forced=picked.size;
const cost=leaves.map(w=>1+0.1*(w.path?.length??0)+(w.code===14?0.03*w.panels:0));
while(open) {
  let best=-1, score=0;
  for(let r=0;r<needed.length;r++) if(needed[r]>0 && needed[r]/cost[r]>score) {
    best=r; score=needed[r]/cost[r];
  }
  if(best<0) throw Error('No covering subset');
  pick(best);
}
// Keep rows in their original order to preserve locality in the arithmetic tables.
const keep=[...picked].sort((a,b)=>a-b);
const newId=new Map(keep.map((r,i)=>[r,i]));
let next=0;
function rebuild(t) {
  if(typeof t==='number') return newId.get(owner[next++]);
  const l=rebuild(t[1]), r=rebuild(t[2]);
  return l===r?l:[t[0],l,r];
}
const tree=rebuild(coverage);
if(next!==cells.length) throw Error('Incomplete tree');
const out={...pack,coverage:tree,regions:keep.map(r=>regions[r]),leaves:keep.map(r=>leaves[r]),
  sourceIndices:keep.map(r=>pack.sourceIndices?.[r]??r)};
fs.writeFileSync(output,JSON.stringify(out));
console.log(JSON.stringify({degree:pack.degree,source:regions.length,kept:keep.length,forced,terminalCells:cells.length}));
