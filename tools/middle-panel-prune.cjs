// Adapt the three-coordinate middle banks to the four-coordinate cover minimizer.
const fs=require('node:fs');
const originalArgs=process.argv;
const clipped=process.argv.includes('--refine');
for(const degree of process.argv.slice(2).filter(x=>x!=='--refine'))for(let k=0;k<6;k++){
  const stem='.lake/middle-packed-'+degree+'-'+k;
  const src=JSON.parse(fs.readFileSync(stem+'.json'));
  const stack=[];
  for(const word of src.words){
    const axis=['a','r','s'].indexOf(word);
    if(axis<0){stack.push(Number(word));continue;}
    const r=stack.pop(),l=stack.pop();stack.push([axis,l,r]);
  }
  if(stack.length!==1)throw Error('Incomplete original cover');
  const input=stem+'-prune-in.json',out=stem+'-prune-out.json';
  const regions=src.cells.map(({b})=>b.map((x,i)=>x/(2**32)*(i<2?5/8:1)).concat(0,1));
  const leaves=src.cells.map(({w})=>({code:w.mode==='pan'?14:0,panels:w.N||0}));
  fs.writeFileSync(input,JSON.stringify({degree,coverage:stack[0],regions,leaves}));
  const entry=require.resolve('./prune-small-bank.cjs');
  process.argv=[process.execPath,entry,input,out];
  delete require.cache[entry];
  try {require(entry);} finally {process.argv=originalArgs;}
  let result=out;
  if(clipped){
    result=stem+'-refined.json';
    const refine=require.resolve('./refine-small-pruning.cjs');
    process.argv=[process.execPath,refine,out,result,'3'];
    delete require.cache[refine];
    try {require(refine);} finally {process.argv=originalArgs;}
  }
  const minimized=JSON.parse(fs.readFileSync(result)),words=[];
  function visit(t){
    if(typeof t==='number'){words.push(String(t));return;}
    visit(t[1]);if(t[0]===3)return;visit(t[2]);words.push(['a','r','s'][t[0]]);
  }
  visit(minimized.coverage);
  const retained={...src,cells:minimized.sourceIndices.map(j=>src.cells[j]),words};
  fs.writeFileSync('.lake/middle-pruned-'+degree+'-'+k+'.json',JSON.stringify(retained));
}
