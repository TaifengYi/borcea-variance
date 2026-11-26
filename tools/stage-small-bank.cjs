// Prepare and export the numerical witnesses for a compressed finite-degree bank.
// Run the emitted Lean input(s), then use "export" on their complete transcripts.
const fs = require('node:fs');
const path = require('node:path');
const [mode, name, register, ...rest] = process.argv.slice(2);
if (!/^[A-Z][A-Za-z0-9]*$/.test(name ?? '') || !register) {
  throw Error('Usage: stage-small-bank.cjs prepare|export BankName register.json [start stop | transcripts...]');
}
const pack = JSON.parse(fs.readFileSync(register, 'utf8'));
const n = pack.degree;
const count = pack.regions.length;
const dir = path.join('Borcea', name);
const source = fs.readFileSync(path.join(dir, 'Physical.lean'), 'utf8');
const critical = source.match(/CriticalRayCertificate\.(Degree\w+)\.lookup/)?.[1];
if (!critical) throw Error('Missing critical table in ' + name);
const deferred = process.env.BORCEA_SMALL_DEFERRED === '1';
const ordinary = deferred ? 'DeferredOrdinary'+n+'.table' : 'Degree'+n+'Ordinary.table';
const prefix = 'Borcea.LowDegreeCover.';
const ordinaryModule = deferred ? 'Borcea.DeferredOrdinary'+n : 'Borcea.Degree'+n+'Ordinary.Table';
const inputs = ['Borcea.'+name+'.Tables', 'Borcea.CriticalRay'+critical, ordinaryModule];
const tables = prefix+name+'.tables';
const crit = 'CriticalRayCertificate.'+critical+'.lookup';
const scratch = '.lake/low-degree-cover';
if (['prepare','prepare-short','prepare-fast','prepare-fast-short'].includes(mode)) {
  const lo = Number(rest[0] ?? 0), hi = Number(rest[1] ?? count);
  if (!Number.isSafeInteger(lo) || !Number.isSafeInteger(hi) || lo < 0 || hi <= lo || hi > count)
    throw Error('Invalid region bounds');
  const short = mode.endsWith('-short');
  const fast = mode.includes('-fast');
  const useParent = process.env.BORCEA_SMALL_PARENT==='1';
  if (useParent && pack.sourceIndices?.length!==count) throw Error('Missing source bank indices');
  const stem = scratch+'/'+name+'-staged-'+lo+'-'+hi+(useParent?'-subset':'')+(fast?'-fast':'')+(short?'-short':'');
  const rawHint = source.includes('SmallPanelChoices.leaf') ? 'e.hint % 2^128' : 'e.hint';
  const verify=process.env.BORCEA_SMALL_VERIFY==='1';
  const runtimeTables=process.env.BORCEA_SMALL_RUNTIME_TABLES==='1';
  const runtimeOrdinary=process.env.BORCEA_SMALL_RUNTIME_ORDINARY==='1';
  const domain=runtimeOrdinary?require('./read-small-ordinary.cjs')(pack,stem+'.rows'):undefined;
  const rawInput = runtimeTables || process.env.BORCEA_SMALL_RAW==='1';
  if(runtimeTables)require('./read-small-tables.cjs')(dir,stem+'.params');
  if (rawInput) {
    const data=fs.readFileSync(path.join(dir,'Data.lean'),'utf8');
    const records=[...data.matchAll(/\b\d+(?:,\d+){8}\b/g)].map(m=>m[0]);
    const entries=Array.from({length:hi-lo},(_,j)=>records[useParent?pack.sourceIndices[j+lo]:j+lo]);
    if(entries.some(x=>!x))throw Error('Missing raw input entry');
    fs.writeFileSync(stem+'.csv',entries.join('\n')+'\n');
  }
  const choose = (fast?'FastReplay':'Staged')+'.candidate tables '+(runtimeOrdinary?'runtimeOrd':ordinary)+' '+crit;
  const alternatives = [];
  if (short) {
    const split=path.join(dir,'InputPath.lean');
    const definitions = fs.readFileSync(process.env.BORCEA_SMALL_PATH_TABLE??
      (fs.existsSync(split)?split:path.join(dir,'Tables.lean')),'utf8');
    const paths = [...definitions.matchAll(/^private def path(\d+) : List ℕ := \[([\d,]*)\]/gm)]
      .map(([,i,values])=>[Number(i),values?values.split(',').map(Number):[]]);
    const byList = new Map(paths.map(([i,values])=>[values.join(','),i]));
    for (const [id,values] of paths) {
      if (id!==alternatives.length) throw Error('Missing path '+id);
      const options = new Set();
      for (const length of [0,1,2,3]) {
        if (length>=values.length) continue;
        const prefix = byList.get(values.slice(0,length).join(','));
        if (prefix!==undefined) options.add(prefix);
      }
      alternatives.push('['+[...options].join(',')+']');
    }
  }
  const emit = [
    ...[...(runtimeTables?['Borcea.SmallReadTables',...inputs.slice(1)]:inputs).map(m=>runtimeOrdinary&&m===ordinaryModule?'Borcea.OrdinaryRead':m),
      rawInput?'Borcea.FastCover':'Borcea.'+name+'.Data',fast?'Borcea.SmallFastProposals':'Borcea.SmallPanelProposals'].map(k=>'import '+k),
    '', 'namespace '+prefix+name, 'open FiniteCells FiniteExclusions', '',
    'set_option maxHeartbeats 0', '',
    ...(runtimeOrdinary?['private def baseOrdinary : OrdinaryTable '+n+' :=',
      '  ⟨'+domain+',by decide +kernel,by decide +kernel,fun _ => none⟩','']:[]),
    ...(useParent&&!rawInput?['private def parentIndices : Array ℕ :=',
      '  (("'+pack.sourceIndices.slice(lo,hi).join(' ')+'".splitOn " ").filterMap String.toNat?).toArray','']:[]),
    ...(rawInput?['private def readEntry (s : String) : IO FastCover.Entry :=',
      '  match (s.splitOn ",").map String.toNat? with',
      '  | [some h,some al,some ah,some rl,some rh,some sl,some sh,some ml,some mh] =>',
      '    pure ⟨h,⟨⟨al,ah⟩,⟨rl,rh⟩,⟨sl,sh⟩,⟨ml,mh⟩⟩⟩',
      '  | _ => throw <| IO.userError "Invalid dyadic bank entry"','']:[]),
    ...(short ? [
      'private def prefixes : Array (List ℕ) := #['+alternatives.join(',')+']','',
      'private def propose '+(runtimeTables?'(tables : SmallTables '+n+') ':'')+(runtimeOrdinary?'(runtimeOrd : OrdinaryTable '+n+') ':'')+'(h : Hint) (b : Cell) : Option ℕ := Id.run do',
      '  let pathId := (h.code >>> 64) % 2^20',
      '  for k in prefixes[pathId]?.getD [] do',
      '    let shortened : Hint := ⟨h.code - (pathId <<< 64) + (k <<< 64)⟩',
      '    if let some result := '+choose+' shortened b then',
      '      if result%2=0 || (Staged.unpack (result/2)).panels ≤ max 4 ((h.code/32)%128) then',
      '        return some result',
      '  return '+choose+' h b',''] : []),
    '#eval show IO Unit from do',
    ...(runtimeOrdinary?['  let runtimeOrd ← OrdinaryRead.load baseOrdinary "'+stem+'.rows"']:[]),
    ...(runtimeTables?['  let tables ← ReadTables.read '+n+' "'+stem+'.params"']:[]),
    ...(rawInput?['  let entries ← IO.FS.lines "'+stem+'.csv"']:[]),
    '  IO.FS.withFile "'+stem+'.tsv" .write fun file => do',
    '    let mut bad := 0',
    '    for i in ['+lo+':'+hi+'] do',
    rawInput?'      let e ← readEntry entries[i-'+lo+']!':'      let e := bank.get '+(useParent?'parentIndices[i-'+lo+']!':'i'),
    '      let h : Hint := ⟨'+rawHint+'⟩',
    '      match '+(short?'propose'+(runtimeTables?' tables':'')+(runtimeOrdinary?' runtimeOrd':''):choose)+' h e.region.val with',
    ...(verify?[
      '      | some v =>',
      '        if '+(fast?'FastReplay':'Staged')+'.leaf tables '+(runtimeOrdinary?'runtimeOrd':ordinary)+' '+crit+' ⟨v⟩ e.region.val then',
      '          file.putStrLn s!"{i} {v}"',
      '        else',
      '          bad := bad+1',
      '          file.putStrLn s!"{i} FAIL"',
      '          IO.println s!"Encoded witness rejected at row {i}"'
    ]:['      | some v => file.putStrLn s!"{i} {v}"']),
    '      | none =>',
    '        bad := bad+1',
    '        file.putStrLn s!"{i} FAIL"',
    '        IO.println s!"Rejected region {i}, rule {h.rule}"',
    '      if i%256=0 then file.flush',
    '    IO.println s!"'+name+' ['+lo+','+hi+') rejected {bad} regions"',
    '', 'end '+prefix+name, ''
  ];
  fs.writeFileSync(stem+'.lean', emit.join('\n'));
  console.log(stem+'.lean');
} else if (mode === 'export' || mode === 'stream') {
  if (!rest.length) throw Error('Pass the completed transcript file(s)');
  const hints = new Array(count);
  for (const file of rest) {
    const raw=fs.readFileSync(file,'utf8');
    const complete=mode==='stream'?raw.slice(0,raw.lastIndexOf('\n')+1):raw;
    for (const line of complete.trim().split(/\r?\n/).filter(Boolean)) {
      const match = line.match(/^(\d+) (\d+)$/);
      if (!match) throw Error('Rejected or malformed transcript record: '+line);
      const i=Number(match[1]);
      if (i>=count || hints[i]!==undefined) throw Error('Duplicate or out-of-range region '+i);
      hints[i]=match[2];
    }
  }
  if (mode==='export' && hints.includes(undefined)) throw Error('Incomplete transcript');
  const fast=rest.some(file=>/-fast(?:-short)?\.tsv$/.test(file));
  const family=(process.env.BORCEA_SMALL_VARIANT??(fast?'Fast':'Staged'))+name;
  if (!/^[A-Z][A-Za-z0-9]*$/.test(family)) throw Error('Invalid staged family');
  const moduleStem='Borcea.'+family, ns=prefix+family, out=path.join('Borcea',family);
  fs.mkdirSync(out,{recursive:true});
  const head=modules=>[...modules.map(m=>'import '+m),'','namespace '+ns,'','open FiniteCells FiniteExclusions',
    'set_option maxRecDepth 65536','set_option maxHeartbeats 0','set_option Elab.async false',''];
  const end=['','end '+ns,''];
  const write=(file,lines)=>{
    const target=path.join(out,file+'.lean'),content=lines.join('\n');
    if(!fs.existsSync(target)||fs.readFileSync(target,'utf8')!==content)fs.writeFileSync(target,content);
  };
  const indexed=process.env.BORCEA_SMALL_INDEX==='1';
  const additional=indexed?['Borcea.SmallIndex'+n]:[];
  const guarded=process.env.BORCEA_SMALL_GUARDED==='1';
  const proofTables=guarded?prefix+'Guarded'+name+'.tables':tables;
  const proofInputs=guarded?['Borcea.Guarded'+name,...inputs.slice(1)]:inputs;
  const args=proofTables+' '+(indexed?'SmallIndex'+n+'.ordinary SmallIndex'+n+'.critical':ordinary+' '+crit);
  const replay=fast?'FastReplay':'Staged';
  const exporter=require('./small-region-bank-export.cjs');
  const config={pack,hints,ns,moduleStem,head,end,write,
    deps:[...proofInputs,...additional,fast?'Borcea.SmallFastReplay':'Borcea.SmallPanelReplay'],small:replay+'.leaf '+args,
    physical:replay+'.covered (by decide) (by decide) '+args};
  if(mode==='stream')exporter.stream(config);
  else {
    const streamed=process.env.BORCEA_SMALL_STREAM==='1';
    if(streamed)exporter.stream(config);
    exporter({...config,streamed});
  }
} else {
  throw Error('Expected prepare or export');
}
