// Produce integer upper and lower bounds for the four moduli in a cubic
// Taylor disk. The Lean checker squares each proposed endpoint.
const S = 1n << 44n;
const pt = x => [x,x];
const add = (a,b) => [a[0]+b[0],a[1]+b[1]];
const sub = (a,b) => [a[0]-b[1],a[1]-b[0]];
const min = (a,b) => a<b?a:b;
const max = (a,b) => a>b?a:b;
const times = (n,a) => [n*a[0],n*a[1]];
function mul(a,b) {
  const v = [a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];
  return [v.reduce(min),v.reduce(max)];
}
function sq(a) {
  const l = a[0]**2n, h = a[1]**2n;
  return [a[0]>=0n?l:a[1]<=0n?h:0n,max(l,h)];
}
const point = (x,y) => [pt(x),pt(y)];
const plus = (a,b) => [add(a[0],b[0]),add(a[1],b[1])];
const minus = (a,b) => [sub(a[0],b[0]),sub(a[1],b[1])];
const csq = a => [sub(sq(a[0]),sq(a[1])),times(2n,mul(a[0],a[1]))];
const cmul = (a,b) => [sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))];
const ctimes = (n,a) => [times(n,a[0]),times(n,a[1])];
const norm = a => add(sq(a[0]),sq(a[1]));
function sqrt(n) {
  if (n<2n) return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for (;;) { const y=(x+n/x)>>1n; if (x<=y) return x; x=y; }
}
const ceilSqrt = n => {const q=sqrt(n);return q*q===n?q:q+1n};
function witness(dom,x,y,r) {
  const [bx,by,cx,cy]=dom.map(i=>i.map(v=>BigInt(v*Number(S))));
  const b=[bx,by],c=[cx,cy];
  const z=point(x,y);
  const A=plus(plus(point(S,0n),b),c);
  const K=plus(plus(point(S*S,0n),csq(b)),csq(c));
  const H=ctimes(2n*S,cmul(b,c));
  const D=norm(minus(A,z)), E=norm(minus(minus(cmul(csq(z),z),cmul(K,z)),H));
  const L=norm(minus(ctimes(3n,csq(z)),K)), Q=norm(z);
  const T=3n*(S*S+sq(by)[0])+2n*(sq(bx)[0]+norm(c)[0]);
  const d=ceilSqrt(D[1]), e=ceilSqrt(E[1]), l=sqrt(L[0]), h=ceilSqrt(L[1]);
  const q=sqrt(Q[0]), t=ceilSqrt(Q[1]);
  if (!(r>0n && 3n*(d+r)**2n<=T &&
      (e+3n*t*r*r+r*r*r<=l*r || e+h*r+r*r*r<=3n*q*r*r || e+h*r+3n*t*r*r<=r*r*r))) {
    throw Error("Invalid disk at "+JSON.stringify(dom));
  }
  return [x,y,r,d,e,l,h,q,t];
}
const region = d => "⟨"+[d.slice(0,2),d.slice(2)].map(c=>
  "⟨"+c.map(i=>"⟨"+i.map(v=>BigInt(v*Number(S))).join(",")+"⟩").join(",")+"⟩").join(",")+"⟩";
const scaleInterval = (n,a) => [mul(n,a[0]),mul(n,a[1])];
const conj = a => [a[0],sub(pt(0n),a[1])];
function filter(dom,f) {
  const [x,y,u,v]=dom.map(i=>i.map(k=>BigInt(k*Number(S))));
  const b=[x,y],c=[u,v],one=point(S,0n);
  if(f==="O") return norm(b)[0]>S*S || norm(c)[0]>S*S || sq(y)[1]<sq(v)[0];
  if(f==="L") return norm(minus(b,point(0n,S)))[1]*512n**2n<=S*S &&
    norm(c)[1]*2048n**2n<=S*S;
  const A=plus(plus(one,b),c), K=plus(plus(point(S*S,0n),csq(b)),csq(c));
  const T=add(times(2n,add(pt(S*S),sq(y))),sq(x));
  const D=ctimes(2n,cmul(cmul(plus(one,b),plus(one,c)),plus(b,c)));
  const delta=sub(times(8n,norm(D)),mul(sq(T),T));
  if(f==="P") return delta[1]<=0n;
  if(f!=="S") throw Error("unknown quartic filter");
  const E=minus(ctimes(3n,csq(A)),K);
  const E1=scaleInterval(T,minus(ctimes(6n,cmul(conj(D),A)),scaleInterval(T,conj(E))));
  return sub(sq(delta),times(4n,norm(E1)))[1]<=0n;
}
module.exports={S,witness,region,filter};
