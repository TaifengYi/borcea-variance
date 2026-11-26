const fs = require('node:fs');
const path = require('node:path');

const name=(kind,i)=>kind+String(i).padStart(3,'0');
const chunk=48;
function partLines(pack,hints,part) {
  const first=part*chunk,stop=Math.min(first+chunk,pack.regions.length),values=[];
  const lines=['def '+name('part',part)+' : Bank := fastCoverBank% '+first];
  for(let i=first;i<stop;i++) {
    if(pack.bankKeep && !pack.bankKeep[i]) continue;
    const coords=pack.regions[i].map(x=>x*2**32);
    if(coords.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('Region exceeds coordinate precision');
    values.push([hints[i],...coords].join(','));
  }
  if(!values.length) throw Error('Empty arithmetic bank part '+part);
  for(let k=0;k<values.length;k+=6)lines.push('  "'+values.slice(k,k+6).join(' ')+'"');
  return [...lines,''];
}

// Numerical and geometrical checks are separate, so a covered subdivision
// may reuse a physical witness without performing its arithmetic again.
module.exports = function exportBank({pack,hints,ns,moduleStem,head,end,write,deps,small,physical,streamed=false}) {
  const n=pack.degree, m=n-1, size=pack.regions.length;
  const groups=Number(process.env.BORCEA_SMALL_GROUP??768);
  const partCount=Math.ceil(size/chunk);
  const imports=[...deps,'Borcea.SmallFiniteBank'];
  const data=[...head(['Borcea.FastCover']).map(line=>line.replace('open FiniteCells FiniteExclusions','open FiniteCells')),'open FastCover',''];
  for(let part=0; part<partCount; part++) {
    data.push(...partLines(pack,hints,part));
  }
  function bank(lo,hi,proof) {
    if(hi-lo===1) return name('part',lo)+(proof?'_ok':'');
    const mid=(lo+hi)>>1, l=bank(lo,mid,proof), r=bank(mid,hi,proof);
    return proof?'(Bool.and_eq_true_iff.mpr ⟨'+l+','+r+'⟩)':'(.join '+(mid*chunk)+' '+l+' '+r+')';
  }
  data.push('def bank : Bank := '+bank(0,partCount,false),'');
  write('Data',[...data,...end]);

  const geometry=[...head([moduleStem+'.Data']).map(line=>line.replace('open FiniteCells FiniteExclusions','open FiniteCells')),'open FastCover',''];
  const counts = new WeakMap();
  function countGeometry(t) {
    if(typeof t==='number') {
      if(!Number.isInteger(t)||t<0||t>=size) throw Error('Invalid region index');
      return 1;
    }
    if(!Array.isArray(t)||t.length!==3||![0,1,2,3].includes(t[0]))throw Error('Invalid geometry split');
    const count = countGeometry(t[1]) + countGeometry(t[2]);
    counts.set(t,count);
    return count;
  }
  countGeometry(pack.coverage);
  function geometryTokens(t,tokens) {
    if(typeof t==='number') { tokens.push(String(t)); return; }
    geometryTokens(t[1],tokens);geometryTokens(t[2],tokens);tokens.push('arsm'[t[0]]);
  }
  const rows='(fun j => (bank.get j).region)';
  const coordinates=[0,5*2**32,0,2**32,0,2**32,0,2**32];
  const region=b=>'⟨'+[0,2,4,6].map(j=>'⟨'+b[j]+','+b[j+1]+'⟩').join(',')+'⟩';
  geometry.push('private theorem joinGeometry (b : Region) (axis : Axis) (l r : Tree)',
    '    (hl : FastCover.check '+rows+' l (b.half axis false)=true)',
    '    (hr : FastCover.check '+rows+' r (b.half axis true)=true) :',
    '    FastCover.check '+rows+' (.split axis l r) b=true := Bool.and_eq_true_iff.mpr ⟨hl,hr⟩', '');
  let nextPiece=0;
  function emitGeometry(t,b,root=false) {
    const id=nextPiece++, tree=root?'tree':'tree'+id, proof=root?'geometry':'geometry'+id;
    const box=root?'domain':'region'+id, scope=root?'':'private ';
    const goal=scope+'theorem '+proof+' : FastCover.check '+rows+' '+tree+' '+box+'=true :=';
    geometry.push(scope+'def '+box+' : Region := '+region(b),'');
    if(typeof t==='number' || counts.get(t)<=768) {
      const tokens=[];geometryTokens(t,tokens);
      geometry.push(scope+'def '+tree+' : Tree := lowDegreeTree%');
      for(let k=0;k<tokens.length;k+=60)geometry.push('  "'+tokens.slice(k,k+60).join(' ')+'"');
      geometry.push('',goal+' by decide +kernel','');
    } else {
      const j=2*t[0],mid=Math.floor((b[j]+b[j+1])/2),lo=b.slice(),hi=b.slice();
      lo[j+1]=hi[j]=mid;
      const l=emitGeometry(t[1],lo),r=emitGeometry(t[2],hi),axis='.'+'arsm'[t[0]];
      geometry.push(scope+'def '+tree+' : Tree := .split '+axis+' '+l.tree+' '+r.tree,
        goal,'  joinGeometry '+box+' '+axis+' '+l.tree+' '+r.tree+' '+l.proof+' '+r.proof,'');
    }
    return {tree,proof};
  }
  emitGeometry(pack.coverage,coordinates,true);
  write('Geometry',[...geometry,...end]);
  write('Physical',[...head([...imports,moduleStem+'.Data']),'open FastCover','',
    'def checkLeaf : Hint → Cell → Bool := '+small,'',
    'theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)',
    '    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered '+m+' b.val := by',
    '  intro w hz hv hf c hc within',
    '  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within',
    '  exact '+physical+' (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj',...end]);
  const groupNames=[];
  const streamNames=[], streamProofs=[];
  const width=Math.max(1,Math.floor(groups/chunk));
  for(let i=0;i<partCount;i+=width) {
    const stream=name('Stream',i/width),group=name('Proof',i/width);
    const imports=[moduleStem+'.Physical',...(streamed?[moduleStem+'.'+stream]:[])];
    const body=head(imports).map(line=>
      process.env.BORCEA_SMALL_ASYNC==='1' && line==='set_option Elab.async false'
        ? 'set_option Elab.async true' : line);
    for(let j=i;j<Math.min(i+width,partCount);j++) {
      const part=name('part',j);
      const declaration='theorem '+part+'_ok : '+part+'.test checkLeaf=true :=';
      if(streamed) streamProofs.push(declaration,
        '  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)',
        '    (show '+part+' = '+stream+'.'+part+' from rfl)) '+stream+'.'+part+'_ok','');
      else body.push(declaration+' by','  decide +kernel');
    }
    if(streamed) streamNames.push(moduleStem+'.'+stream);
    else {write(group,[...body,...end]);groupNames.push(group);}
  }
  if(streamed) {
    write('Proofs',[...head([moduleStem+'.Physical',...streamNames]),...streamProofs,...end]);
    groupNames.push('Proofs');
  }
  write('Complete',[...head([moduleStem+'.Geometry',...groupNames.map(g=>moduleStem+'.'+g)]),
    'theorem bank_ok : bank.test checkLeaf=true := '+bank(0,partCount,true),'',
    'theorem covered : SmallCovered '+m+' inner := by',
    '  have same : domain.val=inner := by decide +kernel',
    '  exact same ▸ resolve bank_ok tree domain geometry','',
    'theorem degreeBound {p : ℝ} (hp : 17/10≤p) : DegreeBound '+n+' p := covered.degreeBound (by decide) (by decide) hp',...end]);
  const probe=[...head([moduleStem+'.Physical']),'open FastCover','',
    '#eval do','  let mut bad := 0','  for i in [:'+size+'] do','    let e := bank.get i',
    '    if !checkLeaf ⟨e.hint⟩ e.region.val then','      if bad<12 then IO.println s!"failed region {i}, rule {e.hint%32}"',
    '      bad := bad+1','  IO.println s!"failed regions {bad} of '+size+'"',...end];
  fs.writeFileSync(path.join('.lake','low-degree-cover','small-bank-'+n+'-precheck.lean'),probe.join('\n'));
  console.log(JSON.stringify({n,regions:size,kernelBatches:partCount,proofModules:groupNames.length}));
};

// Each complete group can be submitted to the kernel while other transcript
// rows are still being computed. The final theorem identifies its bank by rfl.
module.exports.stream = function stream({pack,hints,head,end,write,deps,small}) {
  const width=Math.max(1,Math.floor(Number(process.env.BORCEA_SMALL_GROUP??768)/chunk));
  const parts=Math.ceil(pack.regions.length/chunk);
  const ready=[];
  for(let i=0;i<parts;i+=width) {
    const next=Math.min(i+width,parts),limit=Math.min(next*chunk,pack.regions.length);
    let complete=true;
    for(let j=i*chunk;j<limit;j++)if(hints[j]===undefined){complete=false;break;}
    if(!complete)continue;
    const group=name('Stream',i/width),lines=[...head([...deps,'Borcea.FastCover']),
      'namespace '+group,'open FastCover','', 'def checkLeaf : Hint → Cell → Bool := '+small,''];
    for(let part=i;part<next;part++){
      const p=name('part',part);lines.push(...partLines(pack,hints,part),
        'theorem '+p+'_ok : '+p+'.test checkLeaf=true := by decide +kernel','');
    }
    write(group,[...lines,'end '+group,...end]);ready.push(group);
  }
  console.log('Available stream proofs: '+ready.join(' '));
};
