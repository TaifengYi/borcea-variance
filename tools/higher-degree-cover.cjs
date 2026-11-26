// Search for a smaller four-coordinate cover using only rules available to the
// rational replay.  Each leaf records its exact box by its path from the root.
const fs = require('node:fs');
const {decode} = require('./low-degree-cover.cjs');
const {makeProposer,scale} = require('./low-degree-scalar.cjs');
const [root,degree,output] = process.argv.slice(2);
const n=Number(degree);
if (!root || !Number.isInteger(n) || n<7 || n>23) throw Error('Expected register and degree 7–23');
const {inner,rows}=decode(root);
const {proposal,support,fullCatalogue,U0,logN}=makeProposer(root,n,
  {allowFallback:true,geometric:process.env.BORCEA_SIMPLE_FLOOR!=='1'});
const supported=[23,1,2,22,7,3,11,17,13,14,16,15];
const sourceRules=new Set([...supported,4,5,8,20,23]);
const axes='arsm', tokens=[], values=[], failures=[];
let tested=0, leafCount=0, maxDepth=0;
const maxExtra=Number(process.env.BORCEA_EXTRA_DEPTH||13);
const maxNodes=Number(process.env.BORCEA_EXTRA_NODES||1800);
function tryBox(box,preferred,ids) {
  const used=new Set();
  // Every candidate rule starts with the same support bounds on this cell.
  const selected=support(preferred,box,ids);
  for (const code of [preferred,...supported]) {
    if (used.has(code) || !sourceRules.has(code)) continue;
    used.add(code);
    if (code===16 && !(box[0]>0 && box[2]>0 && box[1]*box[3]<=1)) continue;
    if (code===17 && !((n-1)*U0>box[0]*box[0])) continue;
    const candidate=proposal(code,box,ids,selected);
    if (candidate.margin>1e-10) return candidate;
  }
}
function halves(box,axis) {
  const j=2*axes.indexOf(axis), mid=(box[j]+box[j+1])/2;
  const lo=box.slice(),hi=box.slice();
  lo[j+1]=hi[j]=mid;
  return [lo,hi];
}
function walk(source,box,depth,extra,budget) {
  tested++; maxDepth=Math.max(depth,maxDepth);
  const leaf=source && !source.axis;
  const reason=leaf?source.code%32:0;
  let p=leaf?tryBox(box,reason,rows[Math.floor(source.code/64)]):null;
  if (!p && (leaf || !source || (depth>=4 && source.count<=4096)))
    p=tryBox(box,reason,fullCatalogue(box));
  if (p) {
    if (output) {const {margin,...record}=p;tokens.push(values.length);values.push(record);}
    leafCount++;
    return;
  }
  if (!source || leaf) {
    if (!budget) budget={left:maxNodes};
    if (extra>=maxExtra || budget.left--<=0) {failures.push({box,reason,extra});return;}
  }
  const widths=[box[1]-box[0],2*(box[3]-box[2]),2*(box[5]-box[4])],wm=box[7]-box[6];
  let axis=source?.axis;
  if (!axis) {
    const near=box[2]>.985 && box[4]>.95 && box[0]>.95 && box[1]<1.08;
    if (near) {
      const scores=[widths[0],5*widths[1],2*widths[2]];
      axis=axes[scores.indexOf(Math.max(...scores))];
    } else {
      axis=wm>.0003 && wm>2*Math.min(...widths)?'m':axes[widths.indexOf(Math.max(...widths))];
    }
  }
  const [lo,hi]=halves(box,axis);
  walk(source?.l,lo,depth+1,source?.axis?0:extra+1,budget);
  walk(source?.r,hi,depth+1,source?.axis?0:extra+1,budget);
  if(output)tokens.push(axis);
}
walk(inner,[0,5,0,1,0,1,0,1],0,0);
console.log(JSON.stringify({n,tested,leafCount,failed:failures.length,maxDepth,first:failures.slice(0,2)}));
if (output && failures.length===0) fs.writeFileSync(output,JSON.stringify({degree:n,scale,U0,logN,tree:tokens,leaves:values}));
if (failures.length)process.exitCode=1;
