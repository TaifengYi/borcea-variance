// Pack the proposed subdivision into independently kernel-checked subtrees.
const fs=require("node:fs"), path=require("node:path");
const [file,output,maxArg="256",groupArg="16"]=process.argv.slice(2);
const text=fs.readFileSync(file,"utf8"),max=Number(maxArg),group=Number(groupArg);
const stack=[];
for(let i=0;i<text.length;i++){
  const ch=text[i];
  if(ch==="W"){
    const start=i;i=text.indexOf(";",i);
    if(i<0)throw Error("truncated disk");
    stack.push({start,end:i+1,size:1});
  }else if("PSLO".includes(ch)) stack.push({start:i,end:i+1,size:1});
  else if("xyuv".includes(ch)){
    const right=stack.pop(),left=stack.pop();if(!left||!right)throw Error("invalid tree");
    stack.push({start:left.start,end:i+1,size:left.size+right.size,left,right,axis:"xyuv".indexOf(ch)});
  }else throw Error("corrupt opcode");
}
if(stack.length!==1) throw Error("unfinished tree");
const chunks=[],joins=[];
function coord(x) {
  for(let k=0;k<40;k++){const n=x*2**k;if(Number.isInteger(n)) return k?"("+n+"/"+2**k+")":String(n)}
  throw Error("expected a dyadic");
}
function cell(d){return "⟨"+d.map(row=>"⟨"+row.map(coord).join(",")+"⟩").join(",")+"⟩"}
function dyadic(x) {
  for(let k=0;k<40;k++) {
    const n=x*2**k;
    if(Number.isInteger(n)) return "⟨"+n+","+k+"⟩";
  }
  throw Error("expected a dyadic");
}
function region(d){return "⟨"+d.map(row=>"⟨"+row.map(dyadic).join(",")+"⟩").join(",")+"⟩"}
function children(d,k) {
  const [l,h]=d[k],m=(l+h)/2,lo=[...d],hi=[...d];lo[k]=[l,m];hi[k]=[m,h];return [lo,hi];
}
function organize(t,d){
  if(t.size<=max){
    const id=chunks.length;chunks.push({t,d,id});return "tile"+id;
  }
  const [ld,rd]=children(d,t.axis);const a=organize(t.left,ld),b=organize(t.right,rd);
  const id=joins.length;joins.push({id,axis:["a","r","s","m"][t.axis],d,a,b});return "join"+id;
}
const top=organize(stack[0],[[-1,1],[0,1],[-1,1],[-1,1]]);
fs.mkdirSync(output,{recursive:true});
const prefix="namespace Borcea.QuarticEndpoint.Generated\nopen Borcea.FiniteCells\nset_option maxRecDepth 32000\nset_option maxHeartbeats 0\n";
const indices=[];
for(let i=0;i<chunks.length;i+=group){
  const k=Math.floor(i/group),name="Block"+String(k).padStart(4,"0");
  const pieces=["import Borcea.QuarticFast",prefix];
  for(const {t,d,id} of chunks.slice(i,i+group)){
    const data=text.slice(t.start,t.end).match(/.{1,1200}/g);
    pieces.push("theorem tile"+id+" : Valid "+cell(d)+" := by\n  have h := Fast.sound (quarticCover% "+data.map(x=>JSON.stringify(x)).join("\n    ")+") "+region(d)+" (by decide +kernel)\n  convert h using 1 <;> decide +kernel\n");
  }
  pieces.push("end Borcea.QuarticEndpoint.Generated");
  fs.writeFileSync(path.join(output,name+".lean"),pieces.join("\n")+"\n");indices.push(name);
}
const lines=indices.map(n=>"import Borcea.QuarticCertificates."+n);
lines.push(prefix);
for(const {id,axis,d,a,b} of joins)lines.push("private theorem join"+id+" : Valid "+cell(d)+" := Valid.join ."+axis+" "+a+" "+b);
lines.push("theorem covered : Valid unitCell := "+top,"end Borcea.QuarticEndpoint.Generated");
fs.writeFileSync(path.join(output,"Complete.lean"),lines.join("\n")+"\n");
console.log(chunks.length+" subtrees, "+indices.length+" files, "+stack[0].size+" leaves");
