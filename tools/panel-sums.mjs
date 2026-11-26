// Exact proposal for Borcea.PanelSum.total. Lean verifies each proposed bound.
const scale = 1n << 40n;
const positive = x => x < 0n ? 0n : x;
const mulUp = (a,b) => a*b/scale+1n;

function sqrt(n) {
  if (n < 2n) return n;
  let z = 1n << BigInt(Math.ceil(n.toString(2).length/2));
  for (;;) {
    const next = (z+n/z)/2n;
    if (next >= z) return z;
    z = next;
  }
}

function power(x,n) {
  if (n === 0n) return scale;
  const p = power(x,n/2n), q = mulUp(p,p);
  return n%2n === 0n ? q : mulUp(q,x);
}

// Compute the seven fields used by SmallGrid.coefficients on a centroid
// box. Coordinates have denominator 2^32, H has denominator 4096, and
// the cap comes from the low sixteen bits of the encoded panel hint.
export function centroidGridFields(coords,hint,h,mIndex,nPanels) {
  const unit=1n<<32n, m=BigInt(mIndex), N=BigInt(nPanels), e=m-1n;
  const [al,ah,,,sl,sh]=coords.map(BigInt);
  const K=(BigInt(hint)-(1n<<31n))%65536n;
  const ceil=(x,d)=>x<0n ? x/d : (x+d-1n)/d;
  const min=(a,b)=>a<b?a:b;
  const denominator=unit**3n, numerator=al*al*sl;
  const scaledRatio=ceil(m*scale,e);
  const rootPower=power(scaledRatio,e/2n);
  const omission=e%2n===0n ? rootPower : mulUp(rootPower,sqrt(scaledRatio*scale)+1n);
  const root=sqrt(sh*scale*scale/unit)+1n;
  return [
    ceil(-(BigInt(h)*denominator+4096n*numerator)*scale,4096n*denominator*N),
    ceil(numerator*scale,denominator*N*N),
    ceil((K-65536n)*scale,65536n*N),
    ceil(ah*scale,unit*N),
    min(m*root,ceil(m*sh*omission,unit)),
    min(m*scale,ceil(m*sh*scale*m**e,unit*e**e)),
    ceil(m*sh*scale,unit)
  ].map(String);
}

export function panelSum(fields, degreeIndex, panels, mask, recordRoot) {
  const [ql,qs,lin,dist,betaWeight,linearWeight,retainedWeight] = fields.map(BigInt);
  const m=BigInt(degreeIndex), N=BigInt(panels), bits=BigInt(mask), e=positive(m-1n);
  let total=0n;
  for (let j=0n;j<N;j++) {
    const kind=Number(bits>>(2n*j)&3n), d=positive(scale-dist*(j+1n));
    const weight=kind===0 ? betaWeight : kind===1 ? linearWeight : retainedWeight;
    function endpoint(i) {
      const half=kind%2===0;
      let x=positive(half ? scale+ql*i+qs*i*i : scale+lin*i);
      if (kind===2) x=e===0n ? 1n : positive(m*x*scale-d*d)/(e*scale)+1n;
      if (kind===3) x=e===0n ? 1n : positive(m*x-d)/e+1n;
      if (!half) return power(x,e);
      const p=power(x,e/2n);
      if (e%2n===0n) return p;
      const root=sqrt(x*scale);
      if (recordRoot) recordRoot(j,i-j,root);
      return mulUp(p,root+1n);
    }
    total+=weight*((3n*j+1n)*endpoint(j)+(3n*j+2n)*endpoint(j+1n));
  }
  return total;
}

export function verifiedRecord(name, fields, degreeIndex, panels, mask) {
  const bound=panelSum(fields,degreeIndex,panels,mask);
  return `def ${name} : Verified := ⟨⟨⟨${fields.join(',')}⟩,${degreeIndex},${panels},${mask},${bound}⟩,by decide +kernel⟩`;
}
