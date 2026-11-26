// Check fixed-size blocks independently. Lean releases the reduction graph
// for each `decide` before proceeding to the next block.
export function emitCheckedTree({label,tokens,product,radius,block=40}) {
  const stack=[];
  for(const token of tokens) {
    if(!['a','r','s'].includes(token)) { stack.push({token,size:1});continue; }
    const high=stack.pop(),low=stack.pop();
    stack.push({token,low,high,size:low.size+high.size});
  }
  if(stack.length!==1)throw Error('Invalid postfix tree');
  const rat=x=>{let d=1;while(!Number.isInteger(x*d))d*=2;return d===1?String(x):x*d+'/'+d;};
  const box=b=>'⟨'+[0,2,4].map(k=>'⟨'+rat(b[k])+','+rat(b[k+1])+'⟩').concat('⟨0,1⟩').join(',')+'⟩';
  const print=(n,arr)=>{if(n.low){print(n.low,arr);print(n.high,arr);}arr.push(n.token);};
  let seq=0;
  const lines=[];
  function output(n,b,root=false) {
    let expr,proof;
    const name=root?label+'Tree':label+'Part'+seq++;
    if(n.size<=block) {
      const words=[]; print(n,words);
      expr='centroidTree%\n'+Array.from({length:Math.ceil(words.length/32)},(_,i)=>
        '  "'+words.slice(32*i,32*i+32).join(' ')+'"').join('\n');
      proof='by decide +kernel';
    } else {
      const i=2*['a','r','s'].indexOf(n.token),l=[...b],r=[...b];
      l[i+1]=r[i]=(b[i]+b[i+1])/2;
      const lo=output(n.low,l),hi=output(n.high,r);
      expr='.split .'+n.token+' '+lo+' '+hi;
      proof='Bool.and_eq_true_iff.mpr ⟨'+lo+'_ok,'+hi+'_ok⟩';
    }
    lines.push((root?'def ':'private def ')+name+' : Tree := '+expr,
      'private theorem '+name+'_ok : accepts sharedFloor WideLog.register ('+product+') '+label+' '+name+' '+box(b)+'=true := '+proof,'');
    return name;
  }
  output(stack[0],[0,radius,0,1,0,1],true);
  return lines;
}
