import fs from "node:fs";

// Reconstruct real-ray certificates from the decimal CSV of a native replay.
// All acceptance comparisons below are repeated by the Lean kernel.
const [input, output, moduleName, limitText, reuseInput, reuseModule] = process.argv.slice(2);
if (!input || !output || !moduleName) throw Error("expected input CSV, output Lean path, and namespace");

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}
class Q {
  constructor(n, d = 1n) {
    if (d === 0n) { this.n = 0n; this.d = 1n; return; } // Lean's zero inverse
    const divisor = (d < 0n ? -1n : 1n) * gcd(n, d);
    this.n = n/divisor; this.d = d/divisor;
  }
  static from(value) {
    if (value instanceof Q) return value;
    const match = String(value).match(/^(-?)(\d+)(?:\.(\d*))?(?:[eE]([+-]?\d+))?$/);
    if (!match) throw Error("unparsed number "+value);
    const frac = match[3] ?? "";
    const shift = Number(match[4] ?? 0) - frac.length;
    return new Q((match[1] ? -1n : 1n)*BigInt(match[2]+frac)*10n**BigInt(Math.max(0,shift)),
      10n**BigInt(Math.max(0,-shift)));
  }
  add(value) { const q=Q.from(value); return new Q(this.n*q.d+q.n*this.d,this.d*q.d); }
  sub(value) { return this.add(Q.from(value).neg()); }
  mul(value) { const q=Q.from(value); return new Q(this.n*q.n,this.d*q.d); }
  div(value) { const q=Q.from(value); return new Q(this.n*q.d,this.d*q.n); }
  pow(n) { return new Q(this.n**BigInt(n),this.d**BigInt(n)); }
  neg() { return new Q(-this.n,this.d); }
  abs() { return this.n>=0n ? this : this.neg(); }
  lt(value) { const q=Q.from(value); return this.n*q.d<q.n*this.d; }
  min(q) { return this.lt(q) ? this : q; }
  max(q) { return this.lt(q) ? q : this; }
  lean() { return this.d===1n ? String(this.n) : this.n+"/"+this.d; }
}
const zero=Q.from(0), one=Q.from(1);
function nthRoot(a, exponent) {
  const n=BigInt(exponent);
  if (a<2n) return a;
  const bits=a.toString(2).length;
  let x=1n<<BigInt(Math.ceil(bits/exponent));
  for (;;) {
    const next=((n-1n)*x+a/(x**(n-1n)))/n;
    if (next>=x) return x;
    x=next;
  }
}
const scale=2n**62n, powers=new Map(), logs=new Map();
function power(r, p, q) {
  const key=[r.lean(),p,q].join("/");
  if (!powers.has(key)) {
    const k=nthRoot(r.n**BigInt(p)*scale**BigInt(q)/(r.d**BigInt(p)),q);
    powers.set(key,[k,new Q(k,scale),new Q(k+1n,scale)]);
  }
  return powers.get(key);
}
function logLower(b) {
  const key=b.lean();
  if (!logs.has(key)) {
    let e=0;
    while (!b.lt(2**(e+1))) e++;
    const u=b.sub(2**e).div(b.add(2**e)), u2=u.pow(2);
    let term=u, s=zero;
    for (let i=0;i<18;i++) {s=s.add(term.div(2*i+1));term=term.mul(u2);}
    const exact=Q.from("0.693147180559945309").mul(e).add(s.mul(2));
    const floor=new Q(exact.n*scale/exact.d,scale);
    logs.set(key,[e,floor,logs.size]);
  }
  return logs.get(key);
}
let numLeaves=0, largestDepth=0;
function cover(row,sg,b,c,depth) {
  const {A,B,p,q,C,c1,c2,L,h}=row;
  const y=b.mul(sg), dist=zero.max(A.sub(y)).max(y.sub(B));
  const side=B.lt(y) ? 1 : y.lt(A) ? -1 : 0;
  const [w,lo,hi]=power(dist,p,q), [,lg,idx]=logLower(b);
  const d=c.sub(b).div(b), k=Q.from(sg).div(b), l=c2.neg().div(b.pow(2));
  const v=L.mul(p).div(q).div(dist).mul(side).mul(y);
  const slope=k.neg().sub(l.mul(2)).add(h).sub(c1.mul(y)).add(v.mul(lo).min(v.mul(hi)));
  const error=k.abs().add(l.abs().mul(3)).add(h.div(2));
  const F=k.sub(c1.mul(y)).add(l).add(L.mul(lo)).add(h.mul(lg));
  const bound=F.add(zero.min(slope.mul(d).sub(error.mul(d.pow(2)))));
  if (!bound.lt(C)) {
    numLeaves++; largestDepth=Math.max(largestDepth,depth);
    return ".leaf "+idx+" "+w;
  }
  if (depth>32) throw Error("unproved "+JSON.stringify([row.id,sg,b.lean(),c.lean(),C.lean()]));
  const m=b.add(c).div(2);
  return ".fork ("+cover(row,sg,b,m,depth+1)+") ("+cover(row,sg,m,c,depth+1)+")";
}
const rows=fs.readFileSync(input,"utf8").trim().split(/\r?\n/).map(s=>s.split(","))
  .filter(([,type])=>type==="d" || type==="D").slice(0,Number(limitText||Infinity));
const reused=new Map();
if (reuseInput) {
  for (const line of fs.readFileSync(reuseInput,"utf8").trim().split(/\r?\n/)) {
    const [id,...data]=line.split(",");
    reused.set(data.join(","),id);
  }
}
const out=[];
for (const [id,type,i,j,cs,c1s,c2s,Ls,hs] of rows) {
  const prev=reused.get([type,i,j,cs,c1s,c2s,Ls,hs].join(","));
  if (prev!==undefined) {
    out.push("def row"+id+" : Witness := { "+reuseModule+".row"+prev+" with literalId := "+id+" }",
      "theorem valid"+id+" : row"+id+".valid=true := "+reuseModule+".valid"+prev,"");
    continue;
  }
  const A=Q.from(i).div(64), B=Q.from(j).div(64), C=Q.from(cs);
  const [p,q]=type==="d"?[11,7]:[41,25];
  const [c1,c2,L,h]=[c1s,c2s,Ls,hs].map(Q.from);
  const r={id,A,B,p,q,C,c1,c2,L,h};
  const positive=cover(r,1,one,Q.from(44),0), negative=cover(r,-1,one,Q.from(44),0);
  out.push("private def shared"+id+" : SharedWitness :=","  ⟨"+id+", ⟨"+
    [A.lean(),B.lean(),p,q,C.lean(),c1.lean(),c2.lean(),L.lean(),h.lean()].join(", ")+
    "⟩,","    "+positive+",","    "+negative+"⟩","");
  out.push("def row"+id+" : Witness := (shared"+id+").project tickets",
    "set_option maxHeartbeats 0 in","set_option maxRecDepth 16000 in",
    "theorem valid"+id+" : row"+id+".valid = true := (shared"+id+").check_sound tickets (by decide +kernel)","");
}
out.push("def lookup : ℕ → Option {w : Witness // w.valid=true}");
for (const [id] of rows) out.push("  | "+id+" => some ⟨row"+id+", valid"+id+"⟩");
out.push("  | _ => none","");
out.push("end Borcea.FiniteExclusions.CriticalRayCertificate."+moduleName,"");
const header=["import Borcea.CriticalRaySharedLog"];
if(reuseModule) header.push("import Borcea.CriticalRay"+reuseModule);
header.push("","namespace Borcea.FiniteExclusions.CriticalRayCertificate."+moduleName,"");
for(const [b,[e,ell,i]] of logs) header.push("set_option maxHeartbeats 0 in",
  "private def ticket"+i+" : LogTicket := ⟨"+b+", "+e+", "+ell.lean()+", by decide +kernel⟩");
header.push("","private def tickets : ℕ → LogTicket");
for(const [, [, ,i]] of logs) header.push("  | "+i+" => ticket"+i);
header.push("  | _ => LogTicket.default","");
fs.writeFileSync(output,header.concat(out).join("\n"));
console.log(rows.length+" rows, "+numLeaves+" bins, depth "+largestDepth+", "+logs.size+" distinct logarithms");
