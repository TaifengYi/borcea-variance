// Export a complete quartic cover, or one subtree for a bounded replay.
const fs = require("node:fs"), path = require("node:path");
const {witness,region,filter} = require("./quartic-grid.cjs");
const [file,output,pathBits="",limitArg="256",groupArg="8"] = process.argv.slice(2);
const limit=Number(limitArg), group=Number(groupArg);
const tree=fs.readFileSync(file,"utf8"), stack=[];
for (let i=0;i<tree.length;i++) {
  const ch=tree[i];
  if(ch==="W") {
    const end=tree.indexOf(";",i);
    if(end<0) throw Error("truncated disk");
    stack.push({token:tree.slice(i,end+1),sz:1});
    i=end;
  } else if ("PSLO".includes(ch)) {
    stack.push({token:ch,sz:1});
  } else if ("xyuv".includes(ch)) {
    const r=stack.pop(),l=stack.pop();
    if (!l||!r) throw Error("unbalanced tree");
    stack.push({a:"xyuv".indexOf(ch),l,r,sz:l.sz+r.sz});
  } else throw Error("invalid opcode");
}
if(stack.length!==1) throw Error("incomplete tree");
function cut(d,k,side) {
  const out=[...d],[l,h]=d[k],m=(l+h)/2;
  out[k]=side?[m,h]:[l,m];
  return out;
}
let root=stack[0],box=[[-1,1],[0,1],[-1,1],[-1,1]];
for(const v of pathBits) {
  if(!"01".includes(v)||root.token) throw Error("invalid subtree path");
  const side=Number(v);
  box=cut(box,root.a,side);
  root=side?root.r:root.l;
}
const leaves=[],joins=[],pieces=[];
let disks=0;
function encode(t,d) {
  if(t.token) {
    if(!t.token.startsWith("W")) {
      if(!filter(d,t.token)) throw Error("Invalid "+t.token+" filter at "+JSON.stringify(d));
      return t.token;
    }
    const v=t.token.slice(1,-1).split(",").map(x=>4096n*BigInt(parseInt(x,36)));
    disks++;
    return "W"+witness(d,...v).map(n=>n.toString(36)).join(",")+";";
  }
  return encode(t.l,cut(d,t.a,0))+encode(t.r,cut(d,t.a,1))+"xyuv"[t.a];
}
function walk(t,d,bits="") {
  const begin=leaves.length, joinBegin=joins.length;
  if (t.sz<=limit) {
    const name="tile"+leaves.length;
    leaves.push({name,d,t:encode(t,d)});
    return name;
  }
  const left=walk(t.l,cut(d,t.a,0),bits+"0"),right=walk(t.r,cut(d,t.a,1),bits+"1");
  const name="join"+joins.length;
  joins.push({name,left,right,axis:["a","r","s","m"][t.a],d});
  if(bits.length===3) pieces.push({bits,d,begin,end:leaves.length,joinBegin,joinEnd:joins.length,name});
  return name;
}
const top=walk(root,box), files=[];
fs.mkdirSync(output,{recursive:true});
const ns="Borcea.QuarticEndpoint.Grid.Generated";
const header="namespace "+ns+"\nset_option maxRecDepth 32000\nset_option maxHeartbeats 0\n";
const folder=path.basename(output);
for(let i=0;i<leaves.length;i+=group) {
  const f="Block"+String(i/group).padStart(4,"0");
  files.push(f);
  const lines=["import Borcea.SmallDegreeClosureCover",header];
  for(const {name,d,t} of leaves.slice(i,i+group)) {
    const data=t.match(/.{1,1800}/g).map(x=>JSON.stringify(x)).join("\n    ");
    lines.push("theorem "+name+" : Valid "+region(d)+" :=\n  Cover.sound (quarticGrid% "+data+") _ (by decide +kernel)\n");
  }
  lines.push("end "+ns);
  fs.writeFileSync(path.join(output,f+".lean"),lines.join("\n")+"\n");
}
const links=files.map(f=>"import Borcea."+folder+"."+f);
links.push(header);
function joinLine({name,left,right,axis,d}) {
  return "private theorem "+name+" : Valid "+region(d)+" := Valid.join ."+axis+" "+left+" "+right;
}
for(const {name,left,right,axis,d} of joins) {
  links.push(joinLine({name,left,right,axis,d}));
}
links.push("theorem covered : Valid "+region(box)+" := "+top,"end "+ns);
fs.writeFileSync(path.join(output,"Complete.lean"),links.join("\n")+"\n");
for(const p of pieces) {
  const lines=files.slice(Math.floor(p.begin/group),Math.ceil(p.end/group))
    .map(f=>"import Borcea."+folder+"."+f);
  lines.push(header,...joins.slice(p.joinBegin,p.joinEnd).map(joinLine),
    "theorem covered"+p.bits+" : Valid "+region(p.d)+" := "+p.name,"end "+ns);
  fs.writeFileSync(path.join(output,"Piece"+p.bits+".lean"),lines.join("\n")+"\n");
}
console.log(JSON.stringify({files:files.length,leaves:root.sz,disks,box}));
