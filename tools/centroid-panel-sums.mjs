// Split an integer-grid bank into its Init-only mesh calculations and the
// physical certificate which consumes the verified numerators.
import fs from 'node:fs';
import {verifiedRecord,centroidGridFields} from './panel-sums.mjs';

function write(file,content) {
  if (!fs.existsSync(file) || fs.readFileSync(file,'utf8')!==content) fs.writeFileSync(file,content);
}

for (const degree of process.argv.slice(2)) {
  if (!/^\d+$/.test(degree)) throw new Error('Expected a degree');
  const grid=fs.existsSync(`Borcea/RangeBridgeGrid${degree}.lean`);
  const src=fs.readFileSync(`Borcea/RangeBridge${grid?'Grid':'Fixed'}${degree}.lean`,'utf8');
  const stages=new Map([...src.matchAll(/^def (stage\w+) : Band := ⟨(\d+),(\d+),/gm)]
    .map(([,stage,lo,hi])=>[stage,[Number(lo),Number(hi)]]));
  const namespace=`Borcea.PanelSum.Band${degree}`;
  const pure=['import Borcea.PanelSum','',`namespace ${namespace}`,'', 'set_option maxHeartbeats 0',''];
  let count=0;
  const result=src.replace(/(private def (stage\w+?)Part\d+ : Bank := fastCoverBank% (\d+)\s+((?:"[\d, ]+"\s*)+))([^\n]*verify(?:Grid)?_sound[^\n]*)/g,
    (_,definition,stage,start,records,proof)=>{
      const rows=[...records.matchAll(/(\d+)(?:,\d+){8}/g)].map((r,i)=>({i:Number(start)+i,code:Number(r[1]),coords:r[0].split(',').slice(1)}));
      const selected=rows.filter(r=>r.code>=2**31);
      let used=0;
      const next=proof.replace(/\.quadrature \((-?\d+)\) #\[([^\]]+)\]/g, (_,v,entries)=>{
        const {i,code,coords}=selected[used++];
        const N=4*2**Math.floor((code-2**31)/2**25);
        const [lo,hi]=stages.get(stage);
        const items=grid ? [...entries.matchAll(/⟨(\d+),⟨([-\d,]+)⟩⟩/g)]
          : entries.split(',').map((mask,j)=>[null,mask,centroidGridFields(coords,code,v,lo+j,N).join(',')]);
        if (items.length!==hi-lo+1) throw new Error(`Wrong row count for ${stage}/${i}`);
        const names=items.map(([,mask,values],j)=>{
          const m=lo+j, name=`${stage}Row${i}Degree${m+1}`;
          const fields=values.split(',');
          if(fields.length!==7) throw new Error(`Invalid coefficient row for ${name}`);
          if(grid && fields.join(',')!==centroidGridFields(coords,code,v,m,N).join(','))
            throw new Error('Grid coefficient disagreement at '+name);
          pure.push(verifiedRecord(name,fields,m,N,mask));
          count++;
          return `${namespace}.${name}`;
        });
        return `.quadrature (${v}) #[${names.join(',')}]`;
      });
      if (used!==selected.length) throw new Error(`Unmatched witnesses for ${stage}/${start}`);
      return definition+next.replace(/verify(?:Grid)?_sound/,'verifySums_sound');
    });
  if (!count) throw new Error('No quadrature rows');
  pure.push('',`end ${namespace}`,'');
  if (count>1900) {
    const records=pure.filter(line=>line.startsWith('def '));
    const stem='PanelSums'+degree;
    const middle=Math.ceil(records.length/2);
    for (const [suffix,entries] of [['A',records.slice(0,middle)],['B',records.slice(middle)]]) {
      write('Borcea/'+stem+suffix+'.lean',
        [...pure.slice(0,6),...entries,'','end '+namespace,''].join('\n'));
    }
    write('Borcea/'+stem+'.lean','import Borcea.'+stem+'A\nimport Borcea.'+stem+'B\n');
  } else {
    write(`Borcea/PanelSums${degree}.lean`,pure.join('\n'));
  }
  write(`Borcea/RangeBridgeSums${degree}.lean`,result
    .replace(/import Borcea\.CentroidPanel(?:Grid|Fixed)Bank/,`import Borcea.CentroidPanelSumBank\nimport Borcea.PanelSums${degree}`)
    .replace(/\.RangeBridge\.(?:Grid|Fixed)Band/g,'.RangeBridge.SumBand'));
  console.log(`degree ${degree}: ${count} mesh sums`);
}
