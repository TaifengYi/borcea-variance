// Emit a reusable region bank, its scalar exclusions, and an integer coverage proof.
const fs=require('node:fs'),path=require('node:path');
const [proposal,out,mode='all',startGroupText]=process.argv.slice(2);
if(!proposal||!out)throw Error('Provide the proposal JSON and output module directory');
let {n,regions,tiles}=JSON.parse(fs.readFileSync(proposal));
const name=path.basename(out),mod='Borcea.'+name,ns='Borcea.LowDegreeCover.'+name;
const family=n===5?'FiveScalar':'SixScalar', original=path.join('Borcea',family);
const previous=[];
if(startGroupText!==undefined){
  const startGroup=Number(startGroupText);
  if(!Number.isInteger(startGroup)||startGroup<1)throw Error('Invalid first group');
  const groupName=i=>'Group'+String(i).padStart(3,'0');
  const first=Number(fs.readFileSync(path.join(original,groupName(startGroup)+'.lean'),'utf8').match(/theorem tile(\d+)/)[1]);
  tiles=tiles.filter(t=>t.id>=first);
  const ids=new Set();
  function visit(t){if(typeof t==='number')ids.add(t);else{visit(t[1]);visit(t[2]);}}
  for(const t of tiles)visit(t.tree);
  const used=[...ids].sort((a,b)=>a-b),translate=new Map(used.map((k,i)=>[k,i]));
  const mapTree=t=>typeof t==='number'?translate.get(t):[t[0],mapTree(t[1]),mapTree(t[2])];
  tiles=tiles.map(t=>({...t,tree:mapTree(t.tree)}));
  regions=used.map(k=>regions[k]);
  for(let i=0;i<startGroup;i++)previous.push('Borcea.'+family+'.'+groupName(i));
}
const dep=n===5?['Borcea.LowDegreeScalarInputs','Borcea.FiveScalar.Tables']:
  ['Borcea.LowDegreeGeneralInputs','Borcea.SixScalar.PackedTables','Borcea.Degree6Ordinary.Table'];
const leaf=n===5?'scalarChecks FiveScalar.tables':'degreeChecks SixScalar.tables Degree6Ordinary.table';
const cover=n===5?'Covered':'DegreeCovered 5';
const imports=list=>list.map(s=>'import '+s).join('\n');
const header=list=>imports(list)+'\n\nnamespace '+ns+'\nopen FiniteCells FastCover\n\nset_option maxRecDepth 32000\nset_option maxHeartbeats 0\n\n';
const end='\nend '+ns+'\n';
const write=(file,text)=>{
  const target=path.join(out,file+'.lean'),value=text+end;
  if(!fs.existsSync(target)||fs.readFileSync(target,'utf8')!==value)fs.writeFileSync(target,value);
};
const coord=x=>{const y=x*2**32;if(!Number.isSafeInteger(y)||y<0)throw Error('Region not on grid '+x);return String(y);};
const region=b=>'⟨'+[0,2,4,6].map(i=>'⟨'+coord(b[i])+','+coord(b[i+1])+'⟩').join(',')+'⟩';
const index=i=>String(i).padStart(3,'0');
fs.mkdirSync(out,{recursive:true});
const batch=48; // release the kernel's computation graph between batches
const parts=[];
let data=header(['Borcea.FastCover']);
for(let i=0;i<regions.length;i+=batch){
  const bank='part'+index(parts.length);
  parts.push({name:bank,start:i});
  data+='def '+bank+' : Bank := fastCoverBank% '+i+'\n';
  const group=regions.slice(i,i+batch).map(e=>[e.hint,...e.b.map(coord)].join(','));
  for(let j=0;j<group.length;j+=6)data+='  "'+group.slice(j,j+6).join(' ')+'"\n';
  data+='\n';
}
function combine(lo,hi,proof){
  if(hi-lo===1)return parts[lo].name+(proof?'_ok':'');
  const mid=Math.floor((lo+hi)/2),l=combine(lo,mid,proof), r=combine(mid,hi,proof);
  return proof?'(Bool.and_eq_true_iff.mpr ⟨'+l+','+r+'⟩)':'(.join '+parts[mid].start+' '+l+' '+r+')';
}
data+='def bank : Bank := '+combine(0,parts.length,false)+'\n';
write('Data',data);
function treeWords(t,arr=[]){if(typeof t==='number'){arr.push(t);return arr;}treeWords(t[1],arr);treeWords(t[2],arr);arr.push('arsm'[t[0]]);return arr;}
let footprints=header([mod+'.Data']);
for(const t of tiles){
  const words=treeWords(t.tree);
  footprints+='def tree'+t.id+' : Tree := lowDegreeTree%\n';
  for(let i=0;i<words.length;i+=80)footprints+='  "'+words.slice(i,i+80).join(' ')+'"\n';
  footprints+='def region'+t.id+' : Region := '+region(t.b)+'\n\n';
}
write('Geometry',footprints);
let geomProof=header([mod+'.Geometry']);
for(const t of tiles)geomProof+='theorem included'+t.id+' : check (fun j => (bank.get j).region) tree'+t.id+
  ' region'+t.id+' = true := by decide +kernel\n';
write('GeometryChecked',geomProof);
let check=header([...dep,mod+'.Geometry']);
check+='def leaf := '+leaf+'\n\n#eval do\n  let mut count := 0\n  for i in [:'+regions.length+'] do\n    let e := bank.get i\n    if !(leaf ⟨e.hint⟩ e.region.val) then\n      IO.println s!"bad scalar region {i}"\n      count := count+1\n  IO.println s!"failing scalar regions {count}"\n\n';
check+='private def tiles : Array (Tree × Region) := #['+tiles.map(t=>'(tree'+t.id+',region'+t.id+')').join(',')+']\n\n#eval do\n  let mut count := 0\n  for i in [:tiles.size] do\n    let (t,b) := tiles[i]!\n    if !check (fun j => (bank.get j).region) t b then\n      IO.println s!"bad subdivision tile {i}"\n      count := count+1\n  IO.println s!"failing subdivision tiles {count}"\n';
check=check.replace('  for i in [:tiles.size] do\n    let (t,b) := tiles[i]!',
  '  let mut i := 0\n  for (t,b) in tiles do').replace('  IO.println s!"failing subdivision tiles',
  '    i := i+1\n  IO.println s!"failing subdivision tiles');
check=check.replace('def leaf :=','private def trialLeaf : Hint → Cell → Bool :=').replace('!(leaf','!(trialLeaf');
write('Precheck',check);
if(mode==='proposal')process.exit(0);
let aux=header([...dep,mod+'.Data']);
aux+='def leaf := '+leaf+'\n\n';
aux+='theorem resolve (bank : Bank) (hbank : bank.test leaf = true) (t : Tree) (b : Region)\n    (ok : check (fun j => (bank.get j).region) t b = true) : '+cover+' b.val := by\n  intro w hz hv c hc hb\n  obtain ⟨i,hi⟩ := FastCover.covered (fun j => (bank.get j).region) t ok hb\n';
const conclude=n===5?'Covered.of_checks FiveScalar.tables':'DegreeCovered.of_checks (by decide) (by decide) SixScalar.tables Degree6Ordinary.table';
aux+='  exact '+conclude+' (.leaf (bank.get i).hint) _ (bank.valid hbank i) w hz hv c hc hi\n';
write('Physical',aux);
const packs=[],perFile=12;
for(let i=0;i<parts.length;i+=perFile){
  const file='Proof'+index(packs.length);packs.push(file);
  let s=header([mod+'.Physical']);
  for(const p of parts.slice(i,i+perFile))s+='theorem '+p.name+'_ok : '+p.name+'.test leaf = true := by decide +kernel\n';
  write(file,s);
}
write('Bank',[header(packs.map(f=>mod+'.'+f)),'theorem bank_ok : bank.test leaf = true :=\n  ',combine(0,parts.length,true),'\n'].join(''));
let tc=header([mod+'.Bank',mod+'.GeometryChecked',...previous]);
if(previous.length)tc+='open '+family+'\n\n';
tc+='private theorem checkedTile {u v : Cell} (h : '+cover+' u) (eqn : u=v) : '+cover+' v := eqn ▸ h\n\n';
for(const t of tiles){
  const file='Block'+String(t.id).padStart(4,'0')+'.lean',src=fs.readFileSync(path.join(original,file),'utf8');
  const stmt=src.match(/theorem tile\d+ : .+? :=/)[0];
  tc+=stmt+'\n  checkedTile (resolve bank bank_ok tree'+t.id+' region'+t.id+' included'+t.id+') (by decide +kernel)\n\n';
}
const all=fs.readFileSync(path.join(original,'Complete.lean'),'utf8');
const start=all.search(/private theorem (?:checkedJoin|join\d+)\b/),stop=all.lastIndexOf('\nend ');
if(start===-1 || stop===-1)throw Error('Missing assembly');
tc+=all.slice(start,stop);
write('Complete',tc);
console.log('Exported '+regions.length+' regions and '+tiles.length+' source tiles to '+out);
