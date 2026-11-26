const axes=['a','r','s']; export const scale=2**32;
const contains=(a,b)=>a.every((x,i)=>i%2===0?x>=b[i]:x<=b[i]);
const volume=b=>(b[1]-b[0])*(b[3]-b[2])*(b[5]-b[4]);
const orders=[[2,3,4,5,0,1],[0,1,4,5,2,3],[5,4,1,0,3,2]];
export const integer=x=>{const v=x*scale;if(!Number.isSafeInteger(v)||v<0)throw Error('Off dyadic grid '+x);return v;};
export function compress(tokens,domain,probe){
  const stack=[],leaves=[];
  for(const word of tokens){const axis=axes.indexOf(word);if(axis<0)stack.push({hint:Number(word)});else {const r=stack.pop(),l=stack.pop();stack.push({axis,l,r});}}
  if(stack.length!==1)throw Error('Malformed tree');
  function visit(node,b){node.b=b;if(node.hint!==undefined){leaves.push(node);return;}const a=2*node.axis,l=b.slice(),r=b.slice();l[a+1]=r[a]=(b[a]+b[a+1])/2;visit(node.l,l);visit(node.r,r);}
  visit(stack[0],domain);
  const remaining=new Set(leaves.sort((a,b)=>volume(b.b)-volume(a.b))), regions=[];
  for(const start of remaining){
    let best={hint:start.hint,b:start.b},covered=[start];
    for(const order of orders){
      const b=[...start.b];let hint=start.hint;
      for(const i of order){
        const v=b[i],stop=domain[i],dist=Math.round(Math.abs(stop-v)*65536),dir=i%2?1:-1;
        if(!dist)continue;
        b[i]=stop;const full=probe(b);if(full!==undefined){hint=full;continue;}
        let lo=0,hi=Math.floor(Math.abs(stop-v)*65536);
        while(lo<hi){const mid=Math.ceil((lo+hi)/2);b[i]=v+dir*mid/65536;
          const h=probe(b);if(h!==undefined){lo=mid;hint=h;}else hi=mid-1;}
        b[i]=v+dir*lo/65536;
      }
      hint=probe(b);if(hint===undefined)continue;
      const hit=[];for(const leaf of remaining)if(contains(leaf.b,b))hit.push(leaf);
      if(hit.length>covered.length || (hit.length===covered.length&&volume(b)>volume(best.b))){best={hint,b};covered=hit;}
    }
    const index=regions.push(best)-1;for(const leaf of covered){remaining.delete(leaf);leaf.id=index;}
  }
  function reduce(node){if(node.id!==undefined)return [String(node.id)];const l=reduce(node.l),r=reduce(node.r);
    for(const x of [l,r])if(x.length===1&&contains(node.b,regions[Number(x[0])].b))return x;
    return [...l,...r,axes[node.axis]];}
  return {regions,words:reduce(stack[0])};
}
