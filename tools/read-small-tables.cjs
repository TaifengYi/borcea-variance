const fs=require('node:fs');
const path=require('node:path');

module.exports=function writeTableInputs(dir,destination) {
  const main=fs.readFileSync(path.join(dir,'Tables.lean'),'utf8');
  const keys=['energy','log','power','path','mass','factor'];
  function rat(s) {
    s=s.trim().replace(/^\(([^()]*)\)$/,'$1');
    if(!/^-?\d+(?:\/\d+)?$/.test(s))throw Error('Unexpected rational '+s);
    return s.includes('/')?s:s+'/1';
  }
  const lines=keys.map((key,k)=>{
    const file=path.join(dir,'Input'+key[0].toUpperCase()+key.slice(1)+'.lean');
    const src=fs.existsSync(file)?fs.readFileSync(file,'utf8'):main;
    const rows=[];
    const re=new RegExp('^private def '+key+'(\\d+) : [^\\n]*? := ([^\\n]+)','gm');
    for(const [,i,value] of src.matchAll(re)){
      if(Number(i)!==rows.length)throw Error('Missing '+key+' row '+rows.length+' in '+dir);
      if(k<3) {
        const pieces=value.match(/^⟨([^,]+),([^,]+),/);
        if(!pieces)throw Error('Malformed numerical row '+value);
        rows.push(rat(pieces[1])+','+rat(pieces[2]));
      } else if(k===3) {
        const list=value.trim().match(/^\[([\d, ]*)\]$/);
        if(!list)throw Error('Malformed path '+value);
        rows.push(list[1].replaceAll(' ',''));
      } else rows.push(rat(value));
    }
    if(!rows.length)throw Error('No '+key+' rows in '+dir);
    return rows.join('|');
  });
  const logN=main.match(/⟨⟨energyAt,logAt,powerAt,([^,]+),/);
  if(!logN)throw Error('Missing degree logarithm');
  lines.push(rat(logN[1]));
  fs.writeFileSync(destination,lines.join('\n')+'\n');
};
