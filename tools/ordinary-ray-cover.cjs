// Propose rational supporting tangents for the ordinary inverse-root rows.
// Acceptance and the real-variable implication are both checked in Lean.
const fs = require('node:fs');
function generate(source, loText, output) {
const lower = Number(loText);
if (!source || !(lower > 0) || !output) {
  throw new Error('Usage: node tools/ordinary-ray-cover.cjs FILE LOWER OUTPUT');
}
const scale = 1048576;
const snap = x => Math.round(x*scale)/scale;
const up = x => Math.ceil(x*scale)/scale;
const asRat = x => '('+Math.round(x*scale)+'/1048576)';
const p = 11, den=7, e=p/den;
function propose(row,sg,lo,hi) {
  const {A,B,k,d,L,C} = row;
  const az = y => Math.max(A,Math.min(B,sg*y+(d/(L*e))**(1/(e-1))));
  const value = y => { const a=az(y);return Math.log(y)-sg*k/y+d*(a-sg*y)-L*Math.abs(a-sg*y)**e; };
  let yl=lo,yh=hi;
  for(let i=0;i<18;i++){
    const u=(2*yl+yh)/3,v=(yl+2*yh)/3;
    if(value(u)>value(v))yh=v;else yl=u;
  }
  for(const y of [(yl+yh)/2,lo,hi,(lo+hi)/2]){
    const h=snap(y), log=up(Math.log(h)+2e-12), a=az(y), sign=a>=sg*y?1:-1;
    const root=Math.max(1/scale,snap(Math.abs(a-sg*y)**(1/den)));
    const vA=d-L*e*root**(p-den)*sign;
    const vY=1/h+(sg===1?k/(h*h):-k/(lo*hi))-sg*vA;
    const constant=log-1+(sg===1?-2*k/h:k*(lo+hi)/(lo*hi))+L*(e-1)*root**p;
    const bound=constant+Math.max(vA*A,vA*B)+Math.max(vY*lo,vY*hi);
    if(bound<C-2e-10)return [h,log,root,sign>0];
  }
}
function go(row,sg,lo,hi,depth) {
  const t=propose(row,sg,lo,hi);
  if(t)return {t};
  if(depth===28)throw new Error('uncovered '+JSON.stringify({id:row.id,sg,lo,hi}));
  const mid=(lo+hi)/2;
  return {left:go(row,sg,lo,mid,depth+1),right:go(row,sg,mid,hi,depth+1)};
}
function leanTree(n){
  if(n.t){const [h,l,r,s]=n.t;return '(.terminal ⟨'+[asRat(h),asRat(l),asRat(r),s].join(',')+'⟩)';}
  return '(.split '+leanTree(n.left)+' '+leanTree(n.right)+')';
}
const lines=['import Borcea.OrdinaryRayChecker','','namespace Borcea.FiniteExclusions.OrdinaryRays.Data',''];
const records=[];
let count=0,leaves=0,fail=[];
for(const s of fs.readFileSync(source,'utf8').trim().split(/\r?\n/)){
  const [id,kind,left,right,cap,d,k,L]=s.split(',');
  if(kind!=='o')continue;
  const C=Number(cap);
  const capInt=Math.ceil(C*1e10);
  const row={id,k:+k,d:+d,L:+L,A:+left/64,B:+right/64,C:capInt/1e10};
  try{
    const negative=go(row,-1,lower,45,0), positive=go(row,1,lower,45,0);
    records.push({row:{...row,id:+id,ell:0,p,q:den},positive,negative});
    const neg=leanTree(negative),pos=leanTree(positive);
    leaves+=(neg.match(/terminal/g)||[]).length+(pos.match(/terminal/g)||[]).length;
    lines.push('def p'+id+' : Profile := ⟨11,7,'+[asRat(row.k),asRat(row.d),asRat(row.L),
      '('+capInt+'/10000000000)','⟨'+left+'/64,'+right+'/64⟩'].join(',')+'⟩');
    for(const [tag,tree] of [['false',neg],['true',pos]]){
      const name='r'+id+'_'+tag;
      lines.push('def '+name+' : Certificate := '+tree,'set_option maxRecDepth 32768 in',
        'set_option maxHeartbeats 0 in','theorem '+name+'_valid : '+name+'.accepts p'+id+' '+tag+
        ' ⟨'+asRat(lower)+',45⟩ := by decide +kernel');
    }
    lines.push('');count++;
  }catch(e){fail.push(String(e));}
}
lines.push('end Borcea.FiniteExclusions.OrdinaryRays.Data','');
fs.writeFileSync(output,output.endsWith('.json') ? JSON.stringify(records) : lines.join('\n'));
return {count,leaves,fail:fail.slice(0,5),failed:fail.length};
}
module.exports={generate};
if(require.main===module){
  const result=generate(...process.argv.slice(2));
  if(result.failed) process.exitCode=1;
  process.stdout.write(JSON.stringify(result)+'\n');
}