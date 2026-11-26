// Try covering a terminal cell by several of the other already certified rectangles.
// All subdivisions here are dyadic; FastCover checks the exported tree independently.
const fs=require('node:fs');
const [input,output,depthText='3']=process.argv.slice(2);
if(!input||!output||input===output)throw Error('Expected distinct input and output registers');
const p=JSON.parse(fs.readFileSync(input,'utf8')), box=p.regions;
const depth=Number(depthText);
if(!Number.isInteger(depth)||depth<0||depth>5)throw Error('Expected depth from 0 through 5');
const full=[0,5,0,1,0,1,0,1], owned=box.map(()=>new Set()), removed=new Set();
const halves=(b,d)=>{const j=2*d,l=b.slice(),r=b.slice();l[j+1]=r[j]=Math.floor((b[j]+b[j+1])*2**31)/2**32;return [l,r]};
const inside=(b,t)=>b[0]>=t[0]&&b[1]<=t[1]&&b[2]>=t[2]&&b[3]<=t[3]&&
  b[4]>=t[4]&&b[5]<=t[5]&&b[6]>=t[6]&&b[7]<=t[7];
const crosses=(b,t)=>b[0]<t[1]&&b[1]>t[0]&&b[2]<t[3]&&b[3]>t[2]&&
  b[4]<t[5]&&b[5]>t[4]&&b[6]<t[7]&&b[7]>t[6];
function index(ids) {
  const b=[Infinity,-Infinity,Infinity,-Infinity,Infinity,-Infinity,Infinity,-Infinity];
  for(const i of ids)for(let j=0;j<8;j+=2){b[j]=Math.min(b[j],box[i][j]);b[j+1]=Math.max(b[j+1],box[i][j+1])}
  if(ids.length<=12)return {b,ids};
  const widths=[0,2,4,6].map(j=>(b[j+1]-b[j])/(j===0?5:1));
  const j=2*widths.indexOf(Math.max(...widths));
  ids.sort((u,v)=>box[u][j]+box[u][j+1]-box[v][j]-box[v][j+1]);
  const m=ids.length>>1;
  return {b,l:index(ids.slice(0,m)),r:index(ids.slice(m))};
}
const catalogue=index(box.map((_,i)=>i));
function candidates(n,b,forbid,ids) {
  if(!crosses(b,n.b))return;
  if(n.ids){for(const i of n.ids)if(i!==forbid&&!removed.has(i)&&crosses(b,box[i]))ids.push(i)}
  else {candidates(n.l,b,forbid,ids);candidates(n.r,b,forbid,ids)}
}
function initial(t,b) {
  if(typeof t==='number'){const v={b,id:t};owned[t].add(v);return v}
  const [l,r]=halves(b,t[0]);return {axis:t[0],l:initial(t[1],l),r:initial(t[2],r)};
}
const tree=initial(p.coverage,full);
function fill(b,ids,remaining) {
  for(const id of ids)if(inside(b,box[id]))return {id,b};
  if(!remaining||!ids.length)return;
  // A missing corner rules out a cover in every possible splitting direction.
  for(let v=0;v<16;v++){
    const pt=[0,1,2,3].map(d=>b[2*d+((v>>d)&1)]);
    if(!ids.some(i=>pt.every((x,d)=>box[i][2*d]<=x&&x<=box[i][2*d+1])))return;
  }
  const orders=[0,1,2,3].map(axis=>{
    const [l,r]=halves(b,axis),li=ids.filter(i=>crosses(l,box[i])),ri=ids.filter(i=>crosses(r,box[i]));
    const score=li.some(i=>inside(l,box[i]))+ri.some(i=>inside(r,box[i]));
    return {axis,l,r,li,ri,score};
  }).sort((a,b)=>b.score-a.score || (a.li.length+a.ri.length)-(b.li.length+b.ri.length));
  for(const o of orders){
    if(o.l[2*o.axis+1]<=o.l[2*o.axis] || o.r[2*o.axis+1]<=o.r[2*o.axis])continue;
    const l=fill(o.l,o.li,remaining-1);if(!l)continue;
    const r=fill(o.r,o.ri,remaining-1);if(r)return {axis:o.axis,l,r};
  }
}
function register(t){if(t.id!==undefined)owned[t.id].add(t);else{register(t.l);register(t.r)}}
const cost=i=>1+(p.leaves[i].path?.length??0)*0.1+(p.leaves[i].code===14?p.leaves[i].panels*0.03:0);
const order=box.map((_,i)=>i).sort((a,b)=>cost(b)/owned[b].size-cost(a)/owned[a].size);
for(const id of order){
  const swaps=[];
  for(const node of owned[id]){
    const ids=[];candidates(catalogue,node.b,id,ids);
    const proof=fill(node.b,ids,depth);
    if(!proof)break;
    swaps.push([node,proof]);
  }
  if(swaps.length!==owned[id].size)continue;
  removed.add(id);owned[id].clear();
  for(const [node,newNode] of swaps){
    delete node.id;Object.assign(node,newNode);register(node);
  }
}
const keep=box.map((_,i)=>i).filter(i=>!removed.has(i));
const remap=new Map(keep.map((id,i)=>[id,i]));
let terminals=0;
function assemble(t){if(t.id!==undefined){terminals++;return remap.get(t.id)}return [t.axis,assemble(t.l),assemble(t.r)]}
const result={...p,regions:keep.map(i=>box[i]),leaves:keep.map(i=>p.leaves[i]),coverage:assemble(tree),
  sourceIndices:keep.map(i=>p.sourceIndices?.[i]??i)};
fs.writeFileSync(output,JSON.stringify(result));
console.log(JSON.stringify({degree:p.degree,input:box.length,retained:keep.length,terminalCells:terminals}));
