// Preserve arithmetic groups already checked by Lean; use pruned rectangles in the rest.
// The kernel independently reconstructs every inclusion in the resulting geometry.
const fs = require('node:fs');
const [source, prune, output, groupSizeText, preserveText] = process.argv.slice(2);
if (!preserveText || output===source || output===prune) throw Error('Expected source, pruned, output, group size and preserved group numbers');
const groupSize=Number(groupSizeText), chunk=48;
const preserve=new Set(preserveText.split(',').map(Number));
if (!Number.isSafeInteger(groupSize)||groupSize<chunk||groupSize%chunk!==0) throw Error('Invalid group size');
const [pack,subset]=[source,prune].map(p=>JSON.parse(fs.readFileSync(p,'utf8')));
if (!subset.sourceIndices || subset.regions.length!==subset.sourceIndices.length) throw Error('Missing subset index map');
const count=pack.regions.length, keep=Array(count).fill(false);
for (const [j,i] of subset.sourceIndices.entries()) {
  if (JSON.stringify(subset.regions[j])!==JSON.stringify(pack.regions[i])) throw Error('Subset differs from parent data');
  keep[i]=true;
}
for (let i=0;i<count;i++) if(preserve.has(Math.floor(i/groupSize))) keep[i]=true;
const remap=new Array(count);
for (let start=0;start<count;start+=chunk) {
  const stop=Math.min(count,start+chunk);
  if (!keep.slice(start,stop).some(Boolean)) keep[start]=true;
  let next=start;
  for(let i=start;i<stop;i++) if(keep[i]) remap[i]=next++;
}
function rewrite(t) {
  if(typeof t==='number') return remap[subset.sourceIndices[t]];
  return [t[0],rewrite(t[1]),rewrite(t[2])];
}
const result={...pack,bankKeep:keep,coverage:rewrite(subset.coverage)};
fs.writeFileSync(output,JSON.stringify(result));
console.log(JSON.stringify({degree:pack.degree,source:count,kept:keep.filter(Boolean).length,preservedGroups:[...preserve]}));
