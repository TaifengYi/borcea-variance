// Propose rational witnesses for the independently checked quartic cover.
// Floating-point calculations choose disks and cuts. Lean checks all endpoints.
const fs = require("node:fs");
const path = require("node:path");
const fiveThirds = process.argv.includes("--five-thirds");
const R = x => [x,x];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[1],a[1]-b[0]];
function mul(a,b) {
  const t=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];
  return [Math.min(...t),Math.max(...t)];
}
function sq(a) {
  const l=a[0]**2,h=a[1]**2;
  return [0<=a[0]?l:a[1]<=0?h:0,Math.max(l,h)];
}
const real=x=>[R(x),R(0)], one=real(1), ca=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])];
const cs=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])], csq=a=>[sub(sq(a[0]),sq(a[1])),mul(R(2),mul(a[0],a[1]))];
const cm=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))];
const scale=(s,a)=>[mul(s,a[0]),mul(s,a[1])],co=a=>[a[0],sub(R(0),a[1])], norm2=a=>add(sq(a[0]),sq(a[1]));
const mag=a=>norm2(a).map(x=>Math.sqrt(x)),mid=x=>(x[0]+x[1])/2;
const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]], minus=(a,b)=>[a[0]-b[0],a[1]-b[1]],times=(s,a)=>[s*a[0],s*a[1]];
const prod=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],ab=a=>Math.hypot(...a);
const quot=(a,b)=>times(1/ab(b)**2,prod(a,[b[0],-b[1]])),pow=(a,p)=>{const r=ab(a)**p,t=Math.atan2(a[1],a[0])*p;return [r*Math.cos(t),r*Math.sin(t)]};
function roots(b,c) {
  const k=plus([1,0],plus(prod(b,b),prod(c,c))),h=prod(b,c),disc=pow(minus(prod(h,h),times(1/27,prod(k,prod(k,k)))),.5);
  const p=plus(h,disc),q=minus(h,disc);
  let u=pow(ab(p)>ab(q)?p:q,1/3);
  if(ab(u)<1e-25)return [[0,0]];
  const out=[];for(let j=0;j<3;j++){out.push(plus(u,times(1/3,quot(k,u))));u=prod(u,[-.5,Math.sqrt(.75)])}return out;
}
const unit=2**32;
const eps=1e-11;
const witness=(i,j,k)=>"W"+i.toString(36)+","+j.toString(36)+","+k.toString(36)+";";
function classify(dom) {
  const [x,y,u,v]=dom,b=[x,y],c=[u,v], ni=cs(b,[R(0),R(1)]);
  if(norm2(ni)[1] <= 1/512**2 && norm2(c)[1] <= 1/2048**2)return "L";
  if(norm2(b)[0]>1 ||norm2(c)[0]>1 ||sq(v)[0]>sq(y)[1])return "O";
  const alpha=ca(ca(one,b),c),k=ca(ca(one,csq(b)),csq(c)),h=scale(R(2),cm(b,c));
  const T=add(add(R(1),sq(y)),mul(R(.5),sq(x))),d=scale(R(2),cm(cm(ca(one,b),ca(one,c)),ca(b,c)));
  const e=cs(scale(R(3),csq(alpha)),k),d0=sub(norm2(d),mul(sq(T),T));
  if(d0[1]<-eps)return "P";
  const e1=scale(T,cs(scale(R(3),cm(co(d),alpha)),scale(T,co(e))));
  if(sub(sq(d0),norm2(e1))[1]<-eps)return "S";
  const targetLo = fiveThirds ? 1 + sq(y)[0] + (2/3)*(sq(x)[0]+norm2(c)[0]) : T[0];
  const rootT=Math.sqrt(targetLo);
  for(const raw of roots([mid(x),mid(y)],[mid(u),mid(v)])) {
    const nums=raw.map(z=>Math.round(z*unit)),w=nums.map(z=>R(z/unit)),margin=rootT-mag(cs(alpha,w))[1];
    if(margin<=eps)continue;
    const err=mag(cs(cs(cm(csq(w),w),cm(k,w)),h))[1]+eps;
    const slope=mag(cs(scale(R(3),csq(w)),k)),Q=3*mag(w)[1];
    for (const f of [.98,.75,.54,.38,.25,.16,.1,.065]) {
      const ri=Math.floor(margin*f*unit),r=ri/unit;
      if(!ri)continue;
      if(err+Q*r*r+r**3 < (slope[0]-eps)*r ||
         err+(slope[1]+eps)*r+r**3 < (Q-eps)*r*r ||
         err+(slope[1]+eps)*r+Q*r*r < r**3)return witness(...nums,ri);
    }
  }
  return null;
}
function axis(dom) {
  const [x,y,u,v]=dom;
  const distB=Math.hypot(mid(x),mid(y)-1),distC=Math.hypot(mid(u),mid(v));
  const fac=Math.max(.75,Math.min(40,1/Math.sqrt(Math.max(distB,distC**(2/3),1e-20))));
  const widths=dom.map((s,i)=>(s[1]-s[0])*(i>1?fac:1));
  const widest=Math.max(...widths);
  let best=-1,axis=0;
  for(let i=0;i<4;i++){
    if(widths[i]<widest/4)continue;
    const count=Number(Boolean(classify(split(dom,i,0))))+Number(Boolean(classify(split(dom,i,1))));
    const score=count+widths[i]/(2*widest);
    if(score>best){best=score;axis=i}
  }
  return axis;
}
function split(dom,ax,side) {
  const out=[...dom], [l,h]=dom[ax], m=(l+h)/2;
  out[ax]=side?[m,h]:[l,m];return out;
}
const stats={ O:0,L:0,P:0,S:0,W:0,F:0,depth:0 };
function cover(dom,depth=0){
  const leaf=classify(dom);stats.depth=Math.max(stats.depth,depth);
  if(leaf){stats[leaf[0]]++;return leaf}
  if(depth>=96){stats.F++; return "F"}
  const ax=axis(dom);
  return cover(split(dom,ax,0),depth+1)+cover(split(dom,ax,1),depth+1)+"xyuv"[ax];
}
if (require.main===module) {
  const result=cover([[-1,1],[0,1],[-1,1],[-1,1]]);
  const where=process.argv[2];
  if(where){if(stats.F)throw Error("Unresolved cells: "+stats.F);fs.writeFileSync(path.resolve(where),result)}
  console.log(JSON.stringify(stats),result.length);
}
module.exports={classify,axis,split};
