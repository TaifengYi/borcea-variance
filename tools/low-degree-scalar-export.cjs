const fs=require('node:fs');
const path=require('node:path');
const {decode}=require('./low-degree-cover.cjs');

const [register,valuesFile,directory]=process.argv.slice(2);
if(!directory)throw new Error('Expected register prefix, scalar values JSON, and Lean output directory');
const pack=JSON.parse(fs.readFileSync(valuesFile,'utf8')), S=pack.scale,n=pack.degree??5,m=n-1;
const moduleName=({5:'FiveScalar',6:'SixScalar'})[n];
if(!moduleName)throw new Error('No physical scalar bridge for degree '+n);
const general=n!==5;
const dest=path.resolve(directory), namespace='Borcea.LowDegreeCover.'+moduleName,moduleStem='Borcea.'+moduleName;
fs.mkdirSync(dest,{recursive:true});

function rational(x) {
  if(x===1.1824)return '(739/625)';
  if(x===1.23717)return '(123717/100000)';
  if(x===0)return '0';
  if(!Number.isFinite(x))throw new Error('Expected rational finite number');
  let k=0,n=x;
  while(!Number.isInteger(n)){k++;n*=2;}
  if(!Number.isSafeInteger(n))throw new Error('Unrepresentable numerator '+x);
  if(k===0)return n<0?'('+n+')':String(n);
  return '('+n+'/'+(1n<<BigInt(k))+')';
}
function catalogue(){
  const rows=[],index=new Map();
  return {rows,get(key,row){
    if(!index.has(key)){index.set(key,rows.length);rows.push(row);}
    return index.get(key);
  }};
}
const energies=catalogue(),logs=catalogue(),powers=catalogue();
const addLog=(x,q)=>logs.get(x+','+q,[x,q]);
const safeGlobal=addLog(40,4);
const noS=addLog(1,0);
const sArgs=new Set();let i=0;
decode(register,(byte,b)=>{
  if(byte%32===3)sArgs.add(b[5]);
});
const sIndex=new Map([...sArgs].sort((a,b)=>a-b).map(x=>[x,addLog(x,x===1?0:Math.ceil((Math.log(x)+2e-10)*S)/S)]));
if(logs.rows.length>(general?1024:128))throw new Error('Too many reciprocal log endpoints');
const {inner}=decode(register,(byte,b)=>{
  const p=pack.leaves[i++],code=byte%32;
  if(p.code!==code)throw new Error('Scalar/source alignment failed');
  const [al,ah,,, ,sh,ml]=b;
  const u=energies.get(ml+','+p.U,[ml,p.U]);
  const logS=code===3?sIndex.get(sh):noS;
  let source=2*safeGlobal;
  if([3,7,11,13,14,16].includes(code)){
    if(p.id<0){
      const y=(Math.ceil(n/m*(p.U+ah*ah)*S)+1)/S;
      const log=Math.ceil((Math.log(y)+2e-10)*S)/S;
      source=2*addLog(y,log);
    }else{
      const power=powers.get(al,[al,p.power]);
      source=(general?2048:512)*p.id+2*power+1;
    }
  }
  if(general){
    if(u>=1024||logS>=1024||p.panels>=128)throw new Error('Packed bounds overflow');
    return String(BigInt(code+32*p.panels+4096*u+4194304*logS)+4294967296n*BigInt(source));
  }
  if(u>=128||logS>=128)throw new Error('Packed bounds overflow');
  return code+32*u+4096*logS+524288*source;
});
if(powers.rows.length>=(general?1024:256)||pack.leaves.length!==i)throw new Error('Packed certificate size mismatch');
const write=(name,lines)=>fs.writeFileSync(path.join(dest,name+'.lean'),lines.join('\n')+'\n');
const imports=(...files)=>files.map(f=>'import '+f);
const head=(deps)=>[...imports(...deps),'','namespace '+namespace,'','open FiniteCells',''];
const end=['','end '+namespace];
const lookupNames=[];
for(const [name,type,data] of [['energy',general?'DegreeEnergyRow '+n:'EnergyRow',energies.rows],['log','LogRow',logs.rows],['power','PowerRow',powers.rows]]){
  const groupFiles=[];
  const chunk=32;
  data.forEach(([a,b],j)=>{
    if(j%chunk!==0)return;
    const group=Math.floor(j/chunk),part=name[0].toUpperCase()+name.slice(1)+String(group).padStart(3,'0');
    const lines=[...head([general?'Borcea.LowDegreeGeneralTables':'Borcea.LowDegreeWitnesses']),'set_option maxRecDepth 16000','set_option maxHeartbeats 0',''];
    groupFiles.push(moduleStem+'.'+part);
    for(let k=j;k<Math.min(j+chunk,data.length);k++){
      const [a,b]=data[k];
      lines.push('def '+name+k+' : '+type+' := ⟨'+rational(a)+','+rational(b)+','+
        (name==='power'?'by decide +kernel,':'')+'by decide +kernel⟩');
    }
    write(part,[...lines,...end]);
  });
  const lookup=name[0].toUpperCase()+name.slice(1)+'Lookup';
  function pick(lo,hi){
    if(hi-lo===1)return name+lo;
    const mid=Math.floor((lo+hi)/2);
    return '(if k<'+mid+' then '+pick(lo,mid)+' else '+pick(mid,hi)+')';
  }
  const contents=[...head(groupFiles),'def '+name+'Lookup (k : ℕ) : '+type+' :=', '  '+pick(0,data.length),...end];
  write(lookup,contents);
  lookupNames.push(moduleStem+'.'+lookup);
}
write('Tables',[...head(lookupNames),general?
  'def tables : DegreeTables '+n+' := ⟨energyLookup,logLookup,powerLookup,'+rational(pack.logN)+',by decide +kernel⟩':
  'def tables : ScalarTables := ⟨energyLookup,logLookup,powerLookup⟩',...end]);
function cell(b){return '⟨'+[0,2,4,6].map(i=>'⟨'+rational(b[i])+','+rational(b[i+1])+'⟩').join(',')+'⟩';}
function pf(t,arr){if(t.axis){pf(t.l,arr);pf(t.r,arr);arr.push(t.axis);}else arr.push(String(t.code));}
let serial=0,joins=[];
const blocks=[];
function emitTree(t,b){
  if(t.count<=(general?768:256)) {
    const index=blocks.length,part='Block'+String(index).padStart(4,'0');
    blocks.push(part);
    const words=[];pf(t,words);
    const deps=general?['Borcea.LowDegreeGeneralInputs','Borcea.Degree'+n+'Ordinary.Table',moduleStem+'.Tables']:
      ['Borcea.LowDegreeScalarInputs',moduleStem+'.Tables'];
    const lines=[...head(deps),'set_option maxRecDepth 16000',
      'set_option maxHeartbeats 0','','private def tree : Tree := lowDegreeTree%'];
    for(let j=0;j<words.length;j+=85)lines.push('  "'+words.slice(j,j+85).join(' ')+'"');
    lines.push('','theorem tile'+index+' : '+(general?'DegreeCovered '+m:'Covered')+' '+cell(b)+' :=',
      general?'  DegreeCovered.of_checks (by decide) (by decide) tables Degree'+n+'Ordinary.table tree _ (by decide +kernel)':
      '  Covered.of_checks tables tree _ (by decide +kernel)');
    write(part,[...lines,...end]);
    return 'tile'+index;
  }
  const axis='arsm'.indexOf(t.axis),mid=(b[axis*2]+b[axis*2+1])/2,lo=b.slice(),hi=b.slice();
  lo[axis*2+1]=mid;hi[axis*2]=mid;
  const left=emitTree(t.l,lo),right=emitTree(t.r,hi),name='join'+(serial++);
  joins.push('private theorem '+name+' : '+(general?'DegreeCovered '+m:'Covered')+' '+cell(b)+' := '+
    (general?'DegreeCovered':'Covered')+'.join _ .'+t.axis+' '+left+' '+right);
  return name;
}
const root=emitTree(inner,[0,5,0,1,0,1,0,1]);
write('Complete',[...head(blocks.map(x=>moduleStem+'.'+x)),...joins,'',
  'theorem covered : '+(general?'DegreeCovered '+m:'Covered')+' inner := '+root,...end]);
console.log(JSON.stringify({energies:energies.rows.length,logs:logs.rows.length,powers:powers.rows.length,blocks:blocks.length}));
