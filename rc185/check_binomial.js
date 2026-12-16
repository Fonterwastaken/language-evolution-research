"use strict";
function audit(){
const bin=(n,k)=>{if(k<0||k>n)return 0;let x=1;for(let i=1;i<=k;i++)x=x*(n-i+1)/i;return Math.round(x)};
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a),rat=(a,b)=>{let g=gcd(a,b);return[a/g,b/g]},string=r=>r.map(String);
let out=[];
for(let n=2;n<=12;n++){
 const c=Array.from({length:n+1},(_,k)=>bin(n,k)),K=Array.from({length:n+1},(_,j)=>Array.from({length:n+1},(_,k)=>Array.from({length:j+1},(_,l)=>(l%2?-1:1)*bin(j,l)*bin(n-j,k-l)).reduce((a,b)=>a+b,0)));
 const F=mask=>K.map((row,j)=>{let a=BigInt(row.reduce((s,v,k)=>s+v*((mask>>k&1)?1:-1),0));return BigInt(c[j])*a*a});
 const masks=2**(n+1),all=masks-1,thresholds=[...new Set([Math.floor(n/2)+1,Math.ceil(n/2)].flatMap(k=>{let f=all^(2**k-1);return[f,all^f]}))].sort((a,b)=>a-b);
 const A=BigInt(c.reduce((s,v,k)=>s+v*Math.abs(n-2*k),0)),m=BigInt(Math.min(...c.map((v,k)=>v*Math.abs(n-2*k)).filter(v=>v>0))),den=BigInt(n)*4n**BigInt(n),u=A*A,l=(A-2n*m)**2n,t=rat(u-l,den-l);
 const choose=[{kind:"high-noise interior",t:rat(t[0],2n*t[1])}];
 if(n%2===0){let C=BigInt(c[n/2]),D=4n**BigInt(n)*BigInt(2*n);choose.push({kind:"low-noise nonmonotonicity",t:rat(D-C*C,D)})}
 if(n===2)for(let [a,b] of [[1n,2n],[2n,3n],[3n,4n]])choose.push({kind:"two-student exact boundary",t:[a,b]});
 let runs=choose.map(({kind,t:[a,b]})=>({kind,a,b,weights:Array.from({length:n+1},(_,j)=>a**BigInt(j)*b**BigInt(n-j)),best:-1n,opts:[],maxThreshold:-1n}));
 for(let f=0;f<masks;f++){
  const W=F(f);if(W.reduce((s,v)=>s+v,0n)!==4n**BigInt(n))throw Error("Parseval");
  if(thresholds.includes(f)?BigInt(n)*W[1]!==u:BigInt(n)*W[1]>l)throw Error("first-level certificate");
  let monotone=Array.from({length:n+1},(_,i)=>f>>i&1).slice(1).every((v,i)=>v>=(f>>i&1))||Array.from({length:n+1},(_,i)=>f>>i&1).slice(1).every((v,i)=>v<=(f>>i&1));
  for(let r of runs){let v=W.reduce((s,w,j)=>j?s+w*r.weights[j]:s,0n);if(v>r.best){r.best=v;r.opts=[f]}else if(v===r.best)r.opts.push(f);if(monotone&&v>r.maxThreshold)r.maxThreshold=v}
 }
 for(let r of runs){if(r.kind==="high-noise interior"&&JSON.stringify(r.opts)!==JSON.stringify(thresholds))throw Error("threshold");
 if(r.kind==="low-noise nonmonotonicity"&&r.best<=r.maxThreshold)throw Error("counterexample");
 if(n===2&&r.kind==="two-student exact boundary"){let opts=r.a*3n<r.b*2n?thresholds:r.a*3n===r.b*2n?[1,2,3,4,5,6]:[2,5];if(JSON.stringify(r.opts)!==JSON.stringify(opts))throw Error("exact phase")}
 }
 out.push({students:n,ruleCount:masks,firstLevelMax:string(rat(u,den)),firstLevelNonthresholdUpper:string(rat(l,den)),sufficientRhoSquared:string(t),thresholdMasks:thresholds,fixtures:runs.map(r=>({kind:r.kind,rhoSquared:[String(r.a),String(r.b)],optima:r.opts,maxBrier:string(rat(r.best,4n**BigInt(n+1)*r.b**BigInt(n))),strictlyBeatsAllMonotone:r.best>r.maxThreshold}))});
}
return {exact:true,fixtures:out,totalRuleEvaluations:out.reduce((s,v)=>s+v.ruleCount*v.fixtures.length,0)};
}
console.log(JSON.stringify(audit(),null,2));
