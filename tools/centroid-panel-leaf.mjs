// Propose four-profile quadrature leaves. Lean recomputes their rational scores.
const precision = 2 ** 40;
const upward = x => Math.ceil(x * precision + 0.001) / precision;

function acceptsPanel({al,ah,rh,sl,sh,curvature,K,P},m,count) {
  const root = upward(Math.sqrt(sh));
  const cutoff = 1 - K ** m - m/(m+1)*Math.min(P,2*ah)*rh*root**m;
  if (cutoff <= 0) return false;
  const exp = m-1, ratio=m/exp;
  const betaFactor = Math.min(root, upward(ratio**(exp/2))*sh);
  const linearFactor = Math.min(1,ratio**exp*sh);
  const A = al*al*sl;
  const endpoint = x => [Math.max(0,1-curvature*x-A*x*(1-x)), 1-(1-K)*x];
  let previous = endpoint(0), total = 0;
  for (let j=0;j<count;j++) {
    const x=j/count,y=(j+1)/count,next=endpoint(y),d=Math.max(0,1-ah*y);
    const chord=(u,v) => ((2*x+y)*u+(x+2*y)*v)/(6*count);
    const [bx,lx]=previous,[by,ly]=next;
    const beta=betaFactor*chord(upward(bx**(exp/2)),upward(by**(exp/2)));
    const linear=linearFactor*chord(upward(lx**exp),upward(ly**exp));
    const retained=(z,delta,e) => upward(Math.max(0,(m*z-delta)/exp)**e);
    const rb=sh*chord(retained(bx,d*d,exp/2),retained(by,d*d,exp/2));
    const rl=sh*chord(retained(lx,d,exp),retained(ly,d,exp));
    total+=Math.min(beta,linear,rb,rl);
    if (ah*ah*m*total>=cutoff-2e-8) return false;
    previous=next;
  }
  return true;
}

export function panelLeaf(cell) {
  for(let level=0;level<=3;level++) {
    let valid=true;
    for(let m=cell.L;m<=cell.H;m++) {
      if(!acceptsPanel(cell,m,4*2**level)){valid=false;break;}
    }
    if(valid) return 2147483648+cell.id+65536*cell.bCode+33554432*level;
  }
}
