// Serialize untrusted search witnesses. Each row is accepted by a closed Lean check.
const fs = require('node:fs');
const path = require('node:path');
const [rayFile, arcFile, degreeArg, lowerArg, stem, proposalFile] = process.argv.slice(2);
const degree = Number(degreeArg);
const lower = Number(lowerArg);
if (!Number.isSafeInteger(degree) || !(lower > 0) || !/^[A-Z][a-zA-Z0-9]*$/.test(stem)) {
  throw new Error('Usage: node tools/emit-ordinary-rows.cjs rays.json arcs.json DEGREE LOWER ModuleName [proposal.json]');
}
function dyadic(x) {
  if (!Number.isFinite(x)) throw new Error('Expected a finite rational');
  let denominator = 1;
  while (!Number.isInteger(x * denominator)) denominator *= 2;
  if (!Number.isSafeInteger(x * denominator)) throw new Error('Inexact witness integer');
  return denominator === 1 ? String(x) : '(' + (x * denominator) + '/' + denominator + ')';
}
function tuple(items) {return '⟨' + items.join(', ') + '⟩';}
function ray(t) {
  if (t.t) return '(.terminal ' + tuple(t.t.map((x,i)=>i===3 ? String(x) : dyadic(x))) + ')';
  return '(.split ' + ray(t.left) + ' ' + ray(t.right) + ')';
}
function square(t) {return tuple([t.a,t.y,t.power].map(dyadic));}
function guard(g) {return tuple([dyadic(g.w),dyadic(g.aPower),square(g.t1),square(g.t2)]);}
function endpoint(e) {return tuple([e.h,e.log,e.rt,e.α,e.γ].map(dyadic));}
function arc(a) {
  if (a.length===4) return '(.ends ' + endpoint(a[2]) + ' ' + endpoint(a[3]) + ')';
  return '(.split ' + arc(a[0]) + ' ' + arc(a[1]) + ')';
}
function radial(t) {
  if (t.empty) return '(.empty ' + guard(t.empty) + ')';
  if (t.ang) return t.guard ? '(.guarded ' + guard(t.guard) + ' ' + arc(t.ang) + ')' : '(.full ' + arc(t.ang) + ')';
  return '(.split ' + radial(t.lo) + ' ' + radial(t.hi) + ')';
}
function profile(r) {
  const base = tuple([r.p,r.q,dyadic(r.k),dyadic(r.d),dyadic(r.L),
    '(' + Math.round(r.C*1e10) + '/10000000000)',tuple([dyadic(r.A),dyadic(r.B)])]);
  return tuple([base,dyadic(r.ell),r.p===41 ? '('+(101*degree)+'/100)' : degree,degree-2]);
}
let rows = [rayFile,arcFile].flatMap(f=>JSON.parse(fs.readFileSync(f,'utf8'))).sort((a,b)=>a.row.id-b.row.id);
if (proposalFile) {
  const proposal = JSON.parse(fs.readFileSync(proposalFile, 'utf8'));
  if (proposal.degree !== degree || !Array.isArray(proposal.leaves))
    throw new Error('Ordinary rows and proposal must belong to the same degree');
  const used = new Set();
  for (const leaf of proposal.leaves)
    for (const token of leaf.path ?? [])
      if (token % 2 === 0) used.add(token / 2);
  rows = rows.filter(item => used.has(item.row.id));
  if (rows.length !== used.size || rows.length === 0)
    throw new Error('Could not resolve the ordinary row references in the proposal');
}
const namespace = 'Borcea.LowDegreeCover.'+stem;
const parent = path.join('Borcea', stem);
fs.mkdirSync(parent,{recursive:true});
const domain = tuple([dyadic(lower),45]);
const chunkSize = 48;
const pieces = [];
for (let i=0;i<rows.length;i+=chunkSize) {
  const chunk=rows.slice(i,i+chunkSize);
  const name='Part'+String(i/chunkSize+1).padStart(2,'0');
  const lines=['import Borcea.OrdinaryRowData','', 'namespace '+namespace,
    '', 'open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular',
    'set_option maxRecDepth 32768','set_option maxHeartbeats 0',
    'set_option Elab.async '+(process.env.BORCEA_SMALL_ASYNC==='1'?'true':'false'),''];
  for (const item of chunk) {
    const r=item.row,id=String(r.id);
    lines.push('private def p'+id+' : TraceProfile := '+profile(r));
    if(item.positive) {
      lines.push('private def pos'+id+' : OrdinaryRays.Certificate := '+ray(item.positive),
        'private def neg'+id+' : OrdinaryRays.Certificate := '+ray(item.negative),
        'private theorem checked'+id+' : OrdinaryEvidence p'+id+' '+domain+' :=',
        '  .rays pos'+id+' neg'+id+' rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)');
    } else {
      lines.push('private def cover'+id+' : RadialCover := '+radial(item.tree),
        'private theorem checked'+id+' : OrdinaryEvidence p'+id+' '+domain+' :=',
        '  .angular cover'+id+' (by decide +kernel)');
    }
    lines.push('');
  }
  lines.push('def rows'+name+' : Nat → Option (OrdinaryRow '+domain+')');
  for(const {row:r} of chunk) lines.push('  | '+r.id+' => some ⟨p'+r.id+', checked'+r.id+'⟩');
  lines.push('  | _ => none','','end '+namespace,'');
  fs.writeFileSync(path.join(parent,name+'.lean'),lines.join('\n'));
  pieces.push({name,last:chunk[chunk.length-1].row.id});
}
const main=pieces.map(p=>'import Borcea.'+stem+'.'+p.name);
main.push('','namespace '+namespace,'','open FiniteCells','',
  'def domain : Interval := '+domain,'','def rawEntry (id : Nat) : Option (OrdinaryRow domain) :=');
for(const p of pieces.slice(0,-1)) main.push('  if id ≤ '+p.last+' then rows'+p.name+' id else');
main.push('  rows'+pieces.at(-1).name+' id','','end '+namespace,'');
fs.writeFileSync(path.join(parent,'Rows.lean'),main.join('\n'));
if(degree>5) {
  const table=['import Borcea.OrdinaryTablePhysical','import Borcea.'+stem+'.Rows','',
    'namespace '+namespace,'',
    'def table : OrdinaryTable '+degree+' :=',
    '  ⟨domain, by decide +kernel, by decide +kernel, rawEntry⟩','',
    'end '+namespace,''];
  fs.writeFileSync(path.join(parent,'Table.lean'),table.join('\n'));
}
process.stdout.write(rows.length+' checked row declarations across '+pieces.length+' modules\n');
