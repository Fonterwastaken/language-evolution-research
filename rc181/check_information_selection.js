"use strict";
function audit(){
const pop=x=>{let k=0;while(x){x&=x-1;k++}return k},gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const rat=(a,b)=>{if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]},cmp=([a,b],[c,d])=>a*d-c*b,str=x=>x.map(String);
const entropy=x=>x===0||x===1?0:-x*Math.log2(x)-(1-x)*Math.log2(1-x);
const path=[];
for(let n=2;n<=16;n++)for(const [a,b] of [[1,16],[1,8],[1,4],[0,1]]){
 let best=-1,opts=[],eb=-Infinity,eo=[];const m=Math.floor(n/2);
 for(let f=0;f<2**n;f++){let sum=0,sq=0,k=pop(f),ent=0;for(let i=0;i<n;i++){let x=f>>i&1,y=b*x+a*((i>0?((f>>(i-1)&1)-x):0)+(i<n-1?((f>>(i+1)&1)-x):0));sum+=y;sq+=y*y;if(n<=10)ent+=entropy(y/b)}if(sum!==b*k)throw Error("sum");let v=n*sq-sum*sum;if(v>best){best=v;opts=[f]}else if(v===best)opts.push(f);
 if(n<=10){let z=entropy(k/n)-ent/n;if(z>eb+1e-12){eb=z;eo=[f]}else if(Math.abs(z-eb)<1e-12)eo.push(f)}
 }
 if(best!==b*b*m*(n-m)-2*n*a*(b-a))throw Error("path optimum");
 if(a>0)for(let f of opts){let k=pop(f),bound=0;for(let i=0;i<n-1;i++)bound+=((f>>i)^(f>>(i+1)))&1;if(bound!==1||Math.abs(2*k-n)>1)throw Error("bad opt")}
 if(n<=10&&(JSON.stringify(opts)!==JSON.stringify(eo)||Math.abs(eb-(entropy(m/n)-2*entropy(a/b)/n))>1e-12))throw Error("entropy");
 path.push({n,epsilon:[a,b],tested:2**n,maximum:[best,n*n*b*b],optima:opts.length,entropyNumericalCrossCheck:n<=10});
}
const micro=[];
for(const [a,b] of [[1,16],[1,8],[1,4]]){
 let N=4,M=4,best=-1,opts=[],nonInvariant=0;
 for(let f=0;f<65536;f++){
  let t=[0,1,2,3].map(i=>pop((f>>(i*M))&15)),k=t.reduce((s,x)=>s+x,0),sq=0;
  for(let i=0;i<N;i++){let y=b*t[i]+a*((i>0?t[i-1]-t[i]:0)+(i<N-1?t[i+1]-t[i]:0));sq+=y*y}
  let num=N*sq-b*b*k*k,d=t.reduce((s,x)=>s+Math.min(x,M-x),0),opt=(b*b*4-2*N*a*(b-a))*M*M,def=opt-num;
  if(2*def<(b-4*a)**2*(N-1)*M*d)throw Error("stability");
  if(num>best){best=num;opts=[f]}else if(num===best)opts.push(f);if(d)nonInvariant++;
 }
 if(best!==(b*b*4-2*N*a*(b-a))*M*M||JSON.stringify(opts)!==JSON.stringify([255,65280]))throw Error("micro");
 micro.push({epsilon:[a,b],predicates:65536,nonInvariant,optimalMasks:opts,maximum:[best,N*N*b*b*M*M],stabilityBoundChecks:65536});
}
const scenarios=[];
for(let d=2;d<=4;d++){
 let n=2**d,D=4**d,choose=Array(d+1).fill(0);for(let y=0;y<n;y++)choose[pop(y)]++;
 let common=choose.reduce((a,b)=>a*b,1),rows=[];
 for(let f=0;f<2**n;f++){let k=pop(f),sum=0,sq=0,sums=Array(d+1).fill(0);
  for(let y=0;y<n;y++){let v=0;for(let x=0;x<n;x++)if(f>>x&1)v+=3**(d-pop(x^y));sq+=v*v;sums[pop(y)]+=v;sum+=v}
  if(sum!==k*D)throw Error("mass");let full=BigInt((n*sq-k*k*D*D)*common),count=BigInt(n*sums.reduce((s,v,i)=>s+v*v*(common/choose[i]),0)-k*k*D*D*common);if(count>full)throw Error("DPI");rows.push({f,full,count});
 }
 const bySlope=new Map;for(let x of rows){let s=x.full-x.count,old=bySlope.get(s);if(!old||old.count<x.count)bySlope.set(s,x)}
 const hull=[],intersection=(a,b)=>rat(a.count-b.count,(b.full-b.count)-(a.full-a.count));
 for(let x of [...bySlope.values()].sort((a,b)=>a.full-a.count<b.full-b.count?-1:1)){
  while(hull.length>=2&&cmp(intersection(hull[hull.length-2],hull[hull.length-1]),intersection(hull[hull.length-1],x))>=0n)hull.pop();hull.push(x)
 }
 let active=hull.filter((x,i)=>(i===0||cmp(intersection(hull[i-1],x),[1n,1n])<=0n)&&(i===hull.length-1||cmp(intersection(x,hull[i+1]),[0n,1n])>=0n));
 let knots=[[0n,1n],...active.slice(1).map((x,i)=>intersection(active[i],x)),[1n,1n]],checks=0,at=[];
 for(let i=0;i<knots.length;i++){
  let [u,v]=knots[i],vals=rows.map(x=>v*x.count+u*(x.full-x.count)),best=vals.reduce((a,b)=>a>b?a:b);
  if(best!==active.map(x=>v*x.count+u*(x.full-x.count)).reduce((a,b)=>a>b?a:b))throw Error("envelope");checks+=rows.length;
  at.push({eta:str(knots[i]),optima:rows.filter((x,j)=>vals[j]===best).map(x=>x.f)});
  if(i){let [s,t]=knots[i-1],U=u*t+s*v,V=2n*v*t,mid=rows.map(x=>V*x.count+U*(x.full-x.count)),p=active[i-1],mx=V*p.count+U*(p.full-p.count);if(mid.some(x=>x>mx))throw Error("midpoint");checks+=rows.length}
 }
 const den=BigInt(n*n*D*D*common);
 scenarios.push({d,predicates:rows.length,denominator:String(den),active:active.map(x=>({count:String(x.count),full:String(x.full),functions:rows.filter(y=>y.count===x.count&&y.full===x.full).map(y=>y.f)})),knots:at,exactChecks:checks});
}
return {path,micro,scenarios};
}
console.log(JSON.stringify(audit(),null,2));
