// Extract the degree-148 subdivision from the supplied simple.cpp verifier.
// Usage from Formalization: node tools/export_finite_cells.mjs <C++ compiler> [compiler arguments]
// The integer comparisons and the interpretation of every box are checked in Lean.
import { readFileSync, writeFileSync, mkdirSync, existsSync } from "node:fs";
import { resolve, join } from "node:path";
import { execFileSync } from "node:child_process";

const args=process.argv.slice(2);
const use17=args[0]==="--17-10";
if (use17) args.shift();
const [compiler, ...prefix] = args;
if (!compiler) throw new Error("Supply a C++20 compiler, or --traversal <saved output>.");
const archive = resolve(use17
  ? "../Borcea_Lean/modules/baseline_aca7e05183/endpoint_continuation_20261124/common_17_10"
  : "../Borcea_Lean/modules/current/exponents/33_20/certificate");
const stage = resolve(".lake/degree148-export");
mkdirSync(stage, { recursive: true });
let source = readFileSync(join(archive, "simple.cpp"), "utf8");
function replace(before, after) {
  if (source.split(before).length !== 2) throw new Error("Unexpected source at " + before);
  source = source.replace(before, after);
}
// Postfix order: each leaf carries its original reason, each split its axis.
replace("if((b.ah<=5 && U<I(2001)/2000) || (w=check(b,U,Mh))){++leaves;",
  "if((b.ah<=5 && U<I(2001)/2000) || (w=check(b,U,Mh))){std::putchar('A'+((b.ah<=5 && U<I(2001)/2000)?19:w));++leaves;");
replace("if(depth>14 && (w=check(b,U,Mh,1))){leaves++;",
  "if(depth>14 && (w=check(b,U,Mh,1))){std::putchar('A'+w);leaves++;");
replace("return go(b,depth+1,Ml,mm)&&go(b,depth+1,mm,Mh);",
  "bool ok=go(b,depth+1,Ml,mm)&&go(b,depth+1,mm,Mh);std::putchar('m');return ok;");
replace("return go(l,depth+1,Ml,Mh)&&go(h,depth+1,Ml,Mh);",
  "bool ok=go(l,depth+1,Ml,Mh)&&go(h,depth+1,Ml,Mh);std::putchar(wa>wr&&wa>ws?'a':wr>ws?'r':'s');return ok;");
replace("if((!extra || go({5,7,0,1,0,1},0,0,1)) && go({0,5,0,1,0,1},0,0,1)){",
  "if((!extra || go({5,7,0,1,0,1},0,0,1)) && (std::putchar('\\n'),go({0,5,0,1,0,1},0,0,1))){std::putchar('\\n');");
const id = use17 ? "export17" : "export";
const binary = join(stage, id + (process.platform === "win32" ? ".exe" : ""));
const cpp = join(stage, id + ".cpp");
if (compiler === "--prepare") { writeFileSync(cpp,source); process.exit(0); }
function replay() {
  writeFileSync(cpp, source);
  execFileSync(compiler, [...prefix, "-std=c++20", "-O3", "-fno-fast-math", "-ffp-contract=off",
    "-I", archive, cpp, "-o", binary], {stdio:"inherit"});
  return execFileSync(binary, [...(use17 ? ["17","10"] : ["33","20"]),"148","148"], {encoding:"utf8"});
}
const output = (compiler === "--traversal" ? readFileSync(prefix[0], "utf8") : replay())
  .replaceAll("\r", "");
const [outer, inner, result] = output.split("\n");
const expected = use17 ? readFileSync(join(archive,"replay.log"),"utf8").split(/\r?\n/)
  .find(line=>line.startsWith("PASS n 148 ")) : JSON.parse(readFileSync(join(archive, "records.json"), "utf8"))
  .find(row => row.degree === 148).line;
if (result !== expected || !/^[A-Tarms]+$/.test(inner) || outer !== "")
  throw new Error("Unexpected register replay or partition. " + result);
const stack = [];
for (const token of inner) {
  if ("arsm".includes(token)) {
    const high = stack.pop(), low = stack.pop();
    if (!low) throw new Error("missing children");
    stack.push({axis:"arsm".indexOf(token), low, high});
  } else stack.push(token);
}
if (stack.length !== 1) throw new Error("invalid source tree");

function halves(bounds, axis) {
  const i = 2 * axis, low = bounds.slice(), high = bounds.slice();
  low[i+1] = high[i] = (bounds[i]+bounds[i+1])/2;
  return [low, high];
}

// All proposed subdivisions have a common dyadic denominator. Lean rechecks
// the resulting tree with its independently defined rational predicates.
function canReject([al,ah,rl,rh,sl,sh,ml]) {
  const den = 2n**30n, den2 = den*den, den3 = den2*den;
  const [a0,a1,r0,r1,s0,s1] = [al,ah,rl,rh,sl,sh].map(x=>BigInt(x*Number(den)));
  let u = 578n; // denominator 200
  for (let k=1; k<=5; k++) {
    if (ml >= 2**(-k)) { u=200n+3n*BigInt(k); break; }
  }
  const vn=146n*u, vd=147n*200n;
  const max3=(x,y,z)=>x>y ? (x>z ? x : z) : (y>z ? y : z);
  const d=max3(0n,a0-r1,r0-a1), p=max3(0n,den2-a1*r1,a0*r0-den2);
  return s1*den<r0*r0 || s1*(a1*a1*vd+vn*den2)<den3*vd ||
    (a1*a1*vd+(vn-vd)*den2)*(den-s0)<d*d*den*vd ||
    vn*(s1*den-r0*r0)*den2<p*p*vd ||
    148n*(u*den2+200n*a1*a1)*s1*100n<=107n*147n*200n*den3;
}

function refinements(reason, bounds, fuel) {
  if (canReject(bounds)) return reason;
  if (fuel===0) return null;
  const [al,ah,rl,rh,sl,sh]=bounds;
  const widths=[ah-al,2*(rh-rl),2*(sh-sl)], axis=widths.indexOf(Math.max(...widths));
  const [l,h]=halves(bounds,axis), low=refinements(reason,l,fuel-1);
  if (low===null) return null;
  const high=refinements(reason,h,fuel-1);
  return high===null ? null : low+high+"xyz"[axis];
}

function encode(t,bounds) {
  if (typeof t==="string") return refinements(t,bounds,12) ?? t;
  const [l,h]=halves(bounds,t.axis);
  return encode(t.low,l)+encode(t.high,h)+"arsm"[t.axis];
}
const refined=encode(stack[0],[0,5,0,1,0,1,0,1]);
const rows = refined.match(/.{1,96}/g).map(row => '  "' + row + '"');
const dataFile = use17 ? "Borcea/FiniteCells1710Data.lean" : "Borcea/FiniteCells148Data.lean";
const contents = [
  "import Borcea.FiniteCells", "",
  "/-! Degree 148, inner box of the supplied "+(use17 ? "17/10" : "33/20")+" simple.cpp checker.",
  "Regenerate from the unmodified archive with tools/export_finite_cells.mjs.",
  "The original axes and source reasons are retained; x/y/z are extra bisections. -/",
  "namespace Borcea.FiniteCells", "", "def "+(use17 ? "degree148Tree1710" : "degree148Tree")+" : Tree := dyadicTree%",
  rows.join("\n"), "", "end Borcea.FiniteCells", ""
].join("\n");
if (!existsSync(dataFile) || readFileSync(dataFile,"utf8") !== contents)
  writeFileSync(dataFile,contents);
console.log(result);
