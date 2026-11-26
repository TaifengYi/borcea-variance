import {readFileSync, writeFileSync} from 'node:fs';

const exponent = 11/7;
const grid = 1024;
const denominator = 1048576;
const logPower = 64;
const output = 'Borcea/SeventeenFineLogData.lean';

// This search only proposes the two tangent witnesses. Lean checks the integer powers.
function ray(mark, slope, multiplier, positive) {
  let lo = positive ? mark : 0;
  let hi = 4;
  for (let i = 0; i < 38; i++) {
    const x = (lo + hi) / 2;
    const distance = positive ? x - mark : x + mark;
    const derivative = 1/distance + (positive ? slope : -slope)
      - exponent * multiplier * x ** (exponent-1);
    if (derivative > 0) lo = x;
    else hi = x;
  }
  const x = (lo+hi)/2;
  const distance = positive ? x-mark : x+mark;
  return {distance, value: Math.log(distance) + (positive ? slope : -slope)*x - multiplier*x**exponent};
}

function balance(mark, multiplier) {
  let lo = 0;
  let hi = 2*mark + 0.001;
  for (let i=0; i<35; i++) {
    const slope = (lo+hi)/2;
    if (ray(mark,slope,multiplier,true).value > ray(mark,slope,multiplier,false).value) hi=slope;
    else lo=slope;
  }
  const slope=(lo+hi)/2;
  return {slope,multiplier,positive:ray(mark,slope,multiplier,true),negative:ray(mark,slope,multiplier,false)};
}

function support(mark) {
  let lo=0.3;
  let hi=0.9;
  for (let i=0; i<33; i++) {
    const mid=(lo+hi)/2;
    const left=balance(mark,mid);
    const right=balance(mark,mid+1e-5);
    if(mid+left.positive.value < mid+1e-5+right.positive.value) hi=mid;
    else lo=mid;
  }
  return balance(mark,(lo+hi)/2);
}

const round = x => Math.round(denominator*x);
const upper = x => Math.ceil(denominator*x+1e-8);
const real = x => x/denominator;
const rows=[];
let lastCap=0;
for (let i=0; i<512; i++) {
  const witness=support((i+0.5)/grid);
  const c=round(witness.slope), L=round(witness.multiplier);
  const dp=round(witness.negative.distance), dn=round(witness.positive.distance);
  const hp=upper((Math.abs(real(c)-1/real(dp))/(real(L)*exponent))**(1/4));
  const hn=upper((Math.abs(real(c)+1/real(dn))/(real(L)*exponent))**(1/4));
  const lp=upper(logPower*Math.expm1(Math.log(real(dp))/logPower));
  const ln=upper(logPower*Math.expm1(Math.log(real(dn))/logPower));
  const cp=real(lp)-1+(i+1)/grid/real(dp)+(4/7)*real(L)*real(hp)**11+real(L);
  const cn=real(ln)-1-i/grid/real(dn)+(4/7)*real(L)*real(hn)**11+real(L);
  lastCap=Math.max(lastCap,upper(Math.max(cp,cn))+1);
  rows.push([c,L,dp,dn,hp,hn,lp,ln,lastCap]);
}

const source = ['import Borcea.RootLogData','','namespace Borcea.FiniteExclusions.SharpLog','',
  'set_option maxRecDepth 20000 in','/-- The two tangent witnesses on each closed interval of width 1/1024. -/',
  'def witnesses : Array RootLog.Witness := #[',
  ...rows.map((row,i) => '  ⟨'+row.map(x=>x+'/'+denominator).join(',')+'⟩'+(i+1===rows.length?']':',')),
  '','end Borcea.FiniteExclusions.SharpLog',''].join('\n');
if (process.argv.includes('--check')) {
  if (source !== readFileSync(output,'utf8').replaceAll('\r\n','\n')) throw new Error('Witness table differs.');
} else {
  writeFileSync(output,source);
}
