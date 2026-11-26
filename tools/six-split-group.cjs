// Split large sextic reductions at their existing tree branches. Each child
// is checked at its exact dyadic box, then Lean verifies both midpoint joins.
const fs = require('node:fs');
const path = require('node:path');
const [groupPath, limitText = '96'] = process.argv.slice(2);
const limit = Number(limitText);
if (!groupPath || !Number.isSafeInteger(limit) || limit < 1) throw Error('Expected a group file and a positive leaf limit');
const source = fs.readFileSync(groupPath, 'utf8');
const ids = [...source.matchAll(/^theorem tile(\d+) :/gm)].map(match => Number(match[1]));
if (ids.length === 0) throw Error('Missing sextic tile declarations');
const dir = path.dirname(groupPath);
const head = source.slice(0, source.indexOf('set_option maxHeartbeats 0') + 'set_option maxHeartbeats 0'.length);
const output = [head, '', 'private theorem joinChecked (b : Cell) (ax : Axis) {l r : Cell}',
  '    (hl : DegreeCovered 5 l) (hr : DegreeCovered 5 r)',
  '    (el : b.halve Interval.left ax = l) (er : b.halve Interval.right ax = r) :',
  '    DegreeCovered 5 b := DegreeCovered.join b ax (el.symm ▸ hl) (er.symm ▸ hr)', ''];
function rational(x) {
  let den=1;
  while (!Number.isInteger(x*den)) den*=2;
  if (!Number.isSafeInteger(den) || !Number.isSafeInteger(x*den)) throw Error('Dyadic coordinate overflow');
  return den === 1 ? String(x) : '('+x*den+'/'+den+')';
}
const cell = b => '⟨'+[0,2,4,6].map(j=>'⟨'+rational(b[j])+','+rational(b[j+1])+'⟩').join(',')+'⟩';
for (const id of ids) {
  const original = fs.readFileSync(path.join(dir,'Block'+String(id).padStart(4,'0')+'.lean'),'utf8');
  const stmt = original.match(/theorem tile\d+ : DegreeCovered 5 (.+) :=/)[1];
  const b = [...stmt.matchAll(/(\d+)(?:\/(\d+))?/g)].map(x => Number(x[1])/Number(x[2]??1));
  if (b.length !== 8) throw Error('Invalid tile box');
  const literals = [...original.matchAll(/^  "([^"\n]+)"/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  const stack=[];
  for (const token of literals) {
    if (/^\d+$/.test(token)) stack.push({token,count:1});
    else {
      const r=stack.pop(),l=stack.pop(),axis='arsm'.indexOf(token);
      if (!l || !r || axis<0) throw Error('Invalid postfix tree');
      stack.push({l,r,axis,count:l.count+r.count});
    }
  }
  if (stack.length!==1) throw Error('Invalid tile tree');
  let index=0;
  function tokens(tree, result) {
    if (tree.token!==undefined) result.push(tree.token);
    else { tokens(tree.l,result); tokens(tree.r,result); result.push('arsm'[tree.axis]); }
  }
  function emit(tree, box, top=false) {
    const name=(top?'tile'+id:'tile'+id+'part'+index++), scope=top?'':'private ';
    const type=scope+'theorem '+name+' : DegreeCovered 5 '+cell(box)+' :=';
    if (tree.count<=limit) {
      const words=[];tokens(tree,words);
      output.push('private def '+name+'Tree : Tree := lowDegreeTree%');
      for(let i=0;i<words.length;i+=80)output.push('  "'+words.slice(i,i+80).join(' ')+'"');
      output.push('',type,'  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table '+name+'Tree _ (by decide +kernel)','');
    } else {
      const i=2*tree.axis,mid=(box[i]+box[i+1])/2,lo=box.slice(),hi=box.slice();lo[i+1]=hi[i]=mid;
      const l=emit(tree.l,lo),r=emit(tree.r,hi);
      output.push(type,'  joinChecked _ .'+ 'arsm'[tree.axis]+' '+l+' '+r+' (by decide +kernel) (by decide +kernel)','');
    }
    return name;
  }
  emit(stack[0],b,true);
}
output.push('end Borcea.LowDegreeCover.SixScalar','');
fs.writeFileSync(groupPath,output.join('\n'));
