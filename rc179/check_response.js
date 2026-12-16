"use strict";
function auditBudget(){
 const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
 function* combinations(a,m,i=0,t=[]){yield t;if(!m)return;for(let j=i;j<a.length;j++)yield*combinations(a,m-1,j+1,[...t,a[j]]);}
 const pareto=ps=>{const a=new Map;for(const [r,h] of ps)if(!a.has(h)||a.get(h)>r)a.set(h,r);let best=Infinity;return [...a].sort((a,b)=>a[0]-b[0]).flatMap(([h,r])=>{if(r>=best)return [];best=r;return [[r,h]]});};
 function build(n,m){
  const all=(1<<n)-1, invs=[...combinations(Array.from({length:(1<<(n-1))-1},(_,i)=>2*(i+1)),m)];
  const cut=x=>{for(let j=1;j<n;j++)if(x===(all^((1<<j)-1)))return true;return false};
  function front(inv){let total=[[0,0]];
   for(let j=1;j<n;j++){const memo=new Map;
    function rec(cell,free){let key=cell*2+(free?1:0);if(memo.has(key))return memo.get(key);let pos=0,neg=0;for(let i=0;i<n;i++)if(cell>>i&1){let a=2*i-(2*j-1);pos+=Math.max(a,0);neg+=Math.max(-a,0)}let out=[[Math.min(pos,neg),0]];
     for(let q of inv){let l=cell&q,r=cell&~q;if(!l||!r)continue;for(let [x,h] of rec(l,false))for(let [y,k] of rec(r,false))out.push([x+y,h+k+(free?0:pop(cell))]);}
     out=pareto(out);memo.set(key,out);return out;
    }
    const u=rec(all,true);total=pareto(total.flatMap(([x,h])=>u.map(([y,k])=>[x+y,h+k])));
   }return total;
  }
  let rows=invs.map(inv=>({inv,cut:inv.every(cut),cells:new Set(Array.from({length:n},(_,i)=>inv.reduce((v,q,j)=>v+(((q>>i)&1)<<j),0))).size,front:front(inv)}));
  let one=Math.min(...rows.flatMap(r=>r.front.filter(x=>x[1]===0).map(x=>x[0])));let ratio=[0,1];
  for(let r of rows)for(let [l,h] of r.front)if(h>0&&(one-l)*ratio[1]>ratio[0]*h)ratio=[one-l,h];
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);let g=gcd(ratio[0],ratio[1]*2*(n-1));
  let res={n,m,inventoryCount:rows.length,oneReadRegret:[one,2*n*(n-1)**2],criticalFee:[ratio[0]/g,ratio[1]*2*(n-1)/g],zeroFee:null,low:null,at:null,high:null};
  function opt(a,b){let best=Infinity,rr=[];for(let r of rows){let z=Math.min(...r.front.map(([l,h])=>l*b+a*h));if(z<best){best=z;rr=[]}if(z===best)rr.push(r)}return {min:[best,b*2*n*(n-1)**2],optimalInventories:rr.length,allCuts:rr.every(x=>x.cut),anyCuts:rr.some(x=>x.cut),cellCounts:[...new Set(rr.map(x=>x.cells))].sort((a,b)=>a-b),example:rr[0].inv};}
  res.zeroFee=opt(0,1);res.low=ratio[0]>0?opt(ratio[0],ratio[1]*2):null;res.at=opt(...ratio);res.high=opt(ratio[0]*2+1,ratio[1]);
  if(n===4&&m===2)res.examples=rows.filter(x=>["[8,12]","[10,12]"].includes(JSON.stringify(x.inv)));
  if(m>=2&&m<=n-2&&(!ratio[0]||res.low.anyCuts||!res.high.allCuts||!res.at.anyCuts||res.at.allCuts))throw Error("phase mismatch");
  if(res.zeroFee.cellCounts.length!==1||res.zeroFee.cellCounts[0]!==Math.min(n,2**m))throw Error("capacity mismatch");
  return res;
 }
 return [[4,1],[4,2],[4,3],[5,2],[5,3],[6,2],[6,3]].map(([n,m])=>build(n,m));
}

function auditLearning(){
 const M1=[[3,1,0,0],[1,2,1,0],[0,1,2,1],[0,0,1,3]],perm=[0,2,1,3],M2=perm.map(i=>perm.map(j=>M1[i][j]));
 const rules=[3,12,6,9,5,10],gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
 const rat=(a,b=1n)=>{if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]};
 const sub=([a,b],[c,d])=>rat(a*d-c*b,b*d),mul=([a,b],[c,d])=>rat(a*c,b*d),div=([a,b],[c,d])=>rat(a*d,b*c);
 function transition(M,rules,n,tieDen,direct=false){
  const L=rules.map(r=>M.flatMap(row=>[row.reduce((s,v,i)=>s+v*(1-((r>>i)&1)),0),row.reduce((s,v,i)=>s+v*((r>>i)&1),0)]));const C=Array.from({length:rules.length},()=>Array(rules.length).fill(0n));
  function add(p,c){let mx=p.reduce((a,b)=>a>b?a:b);if(mx===0n)return;let w=p.map((v,i)=>v===mx?i:-1).filter(i=>i>=0);for(let i=0;i<rules.length;i++)for(let j of w)C[i][j]+=c*p[i]*(tieDen/BigInt(w.length))}
  function rec(p,k){if(k){for(let z=0;z<8;z++)rec(p.map((q,i)=>q*BigInt(L[i][z])),k-1);return}add(p,1n)}
  let count=null;if(direct){rec(Array(rules.length).fill(1n),n);count=8**n}else{
  let a=new Map([[Array(rules.length).fill(1n).join(","),1n]]);
  for(let j=0;j<n;j++){let b=new Map;for(let [k,c] of a){let p=k.split(",").map(BigInt);for(let z=0;z<8;z++){let v=p.map((q,i)=>q*BigInt(L[i][z]));if(v.every(x=>x===0n))continue;let key=v.join(",");b.set(key,(b.get(key)||0n)+c)}}a=b}
  for(let [k,c] of a)add(k.split(",").map(BigInt),c);count=a.size}
  let den=tieDen*16n**BigInt(n);if(C.some(r=>r.reduce((a,b)=>a+b,0n)!==den))throw Error("row sum");return {C,den,count,L};
 }
 function lump(C,groups){let T=groups.map(g=>groups.map(h=>h.reduce((s,j)=>s+C[g[0]][j],0n)));for(let i=0;i<groups.length;i++)for(let k of groups[i])for(let j=0;j<groups.length;j++)if(T[i][j]!==groups[j].reduce((s,l)=>s+C[k][l],0n))throw Error("not lumpable");return T}
 function stationary(T,den){let n=T.length,A=Array.from({length:n},(_,i)=>Array.from({length:n+1},(_,j)=>rat(i===n-1?1n:j===n?0n:T[j][i]-(i===j?den:0n))));for(let i=0;i<n;i++){let p=A.findIndex((r,j)=>j>=i&&r[i][0]!==0n);if(p<0)throw Error("singular");[A[p],A[i]]=[A[i],A[p]];let c=A[i][i];A[i]=A[i].map(x=>div(x,c));for(let k=0;k<n;k++)if(k!==i){let q=A[k][i];A[k]=A[k].map((x,j)=>sub(x,mul(q,A[i][j])))}}
  let pi=A.map(r=>r[n]);if(pi.some(x=>x[0]<0n))throw Error("negative");return {stationary:pi.map(x=>Number(x[0])/Number(x[1])),stationaryExact:pi.map(x=>x.map(String)),transitionNumerators:T.map(x=>x.map(String)),denominator:String(den)};
 }
 const balanced=[M1,M2].map(M=>({channel:M,checks:[1,2,3,4,6,8,12].map(n=>{let a=transition(M,rules,n,60n),T=lump(a.C,[[0,1],[2,3],[4,5]]);if(n===4){let b=transition(M,rules,n,60n,true);if(a.C.some((r,i)=>r.some((x,j)=>x!==b.C[i][j])))throw Error("independent sequence enumeration mismatch")}return {n,...stationary(T,a.den),likelihoodClasses:a.count}})}));
 const all=Array.from({length:16},(_,i)=>i),groups=[[0,15],[1,8,14,7],[2,4,13,11],[3,12],[5,10],[6,9]],u=transition(M1,all,4,720720n,true),u2=transition(M1,all,4,720720n);if(u.C.some((r,i)=>r.some((x,j)=>x!==u2.C[i][j])))throw Error("unrestricted mismatch");
 const pair=[M1,M2].map(M=>{let a=transition(M,[12,10],4,2n);return {knownRuleAccuracy:a.L.map(l=>[l.reduce((s,x,i)=>i%2===0?s+Math.max(x,l[i+1]):s,0),16]),tv:[a.L[0].reduce((s,x,i)=>s+Math.abs(x-a.L[1][i]),0),32],fourTrialConditionalCorrect:[String(a.C[0][0]),String(a.C[1][1])],denominator:String(a.den)}});
 return {balancedRuleMasks:rules,balanced,unrestricted:{groups,...stationary(lump(u.C,groups),u.den),sequenceCount:u.count},pair};
}

function auditSymmetry(){
 const pop=x=>{let k=0;while(x){x&=x-1;k++}return k},swap=x=>((x&1)<<1)|((x&2)>>1),scene=(a,b)=>4*a+b,orbits=new Map;for(let a=0;a<4;a++)for(let b=0;b<4;b++){let k=pop(a)+","+pop(a&b);if(!orbits.has(k))orbits.set(k,[]);orbits.get(k).push(scene(a,b))}
 let cons=0,isom=0,both=0,zero=0,checked=0;for(let h=0;h<65536;h++){const Q=i=>(h>>i)&1;let C=true,I=true;for(let a=0;a<4;a++)for(let b=0;b<4;b++){if(Q(scene(a,b))!==Q(scene(a,a&b)))C=false;if(Q(scene(a,b))!==Q(scene(swap(a),swap(b))))I=false}let d=0,D=0;for(let o of orbits.values()){let k=o.reduce((s,i)=>s+Q(i),0);d+=Math.min(k,o.length-k);D+=24*k*(o.length-k)/o.length;}if(D<12*d||D>24*d||((D===0)!==(C&&I)))throw Error("invariance");cons+=Number(C);isom+=Number(I);both+=Number(C&&I);zero+=Number(D===0);checked++}
 return {domainSize:2,scenes:16,predicates:checked,conservative:cons,isomorphismInvariant:isom,both,zeroOrbitDisagreement:zero,quantitativeBound:"distance <= disagreement <= 2*distance"};
}
console.log(JSON.stringify({budget:auditBudget(),learning:auditLearning(),symmetry:auditSymmetry()},null,2));
