"use strict";
function audit(){
const masks=Array.from({length:16},(_,i)=>i),F=3,G=6,x=[[1,0],[1,1],[0,1],[0,0]];
const Ks=[x.map(([a,b])=>Array.from({length:4},(_,j)=>a===b?(j>>1===a?8:0):4)),x.map(([a,b])=>Array.from({length:4},(_,j)=>((j>>1)===a?3:1)*((j&1)===b?3:1)))];
const pop=n=>{let c=0;while(n){n&=n-1;c++}return c};
const lcm=192, laws=Ks.map(K=>masks.map(m=>[0,1].map(y=>{const k=y?pop(m):4-pop(m);return k?Array.from({length:4},(_,z)=>K.reduce((s,r,i)=>s+(((m>>i)&1)===y?r[z]:0),0)*lcm/(16*k)):null})));
function bench(L,prior,labels){
let A=new Map([[prior.map(()=>1n).join(","),1n]]);
for(const y of labels){let B=new Map;for(const [key,c] of A){let a=key.split(",").map(BigInt);for(let z=0;z<4;z++){let p=a.map((v,i)=>v*BigInt(L[prior[i]][y][z]));if(p.every(v=>v===0n))continue;let key=p.join(",");B.set(key,(B.get(key)||0n)+c)}}A=B}
let den=BigInt(lcm)**BigInt(labels.length),mass=prior.map(()=>0n),cor=prior.map(()=>0n);
for(const [key,c] of A){let a=key.split(",").map(BigInt);a.forEach((v,i)=>mass[i]+=v*c);for(const k of [0,2]){let yes=a.reduce((s,v,i)=>s+((prior[i]>>k&1)?v:0n),0n),no=a.reduce((s,v,i)=>s+((prior[i]>>k&1)?0n:v),0n);for(let i=0;i<prior.length;i++){let d=(prior[i]>>k&1)?yes-no:no-yes;cor[i]+=c*a[i]*(d>0n?2n:d===0n?1n:0n)}}}
if(mass.some(v=>v!==den))throw Error("mass");
let num=cor[prior.indexOf(F)]+cor[prior.indexOf(G)],D=8n*den;return {accuracy:Number(num)/Number(D),numerator:String(num),denominator:String(D),likelihoodClasses:A.size};
}
const variants=laws.map((L,i)=>{let classes={};for(let m=1;m<16;m++)(classes[L[m][1].join(",")]??=[]).push(m);let positive=Object.values(classes);let balancedClasses={};for(let m=1;m<15;m++)(balancedClasses[L[m].flat().join(",")]??=[]).push(m);let trials=[];
for(let N of [4,8,12])for(const mode of ["positive","balanced"])for(const priorName of ["two","balanced","unrestricted"]){const prior=priorName==="two"?[F,G]:priorName==="balanced"?masks.filter(m=>pop(m)===2):masks.filter(m=>m>0&&(mode==="positive"||m<15));const labels=Array.from({length:N},(_,j)=>mode==="positive"?1:j%2);trials.push({N,mode,priorName,...bench(L,prior,labels)})}
return {channel:i,positiveClasses:positive,positiveClassCount:positive.length,balancedClassCount:Object.keys(balancedClasses).length,trials};});
let checks=0;for(let a=0;a<=40;a++)for(let b=0;b<=40-a;b++){let x=Ks.map(K=>K[0].reduce((s,v,j)=>s+Math.abs(a*v-b*K[2][j]),0));let expected=6*Math.abs(a-b)+Math.abs(a-9*b)+Math.abs(9*a-b);if(x[0]!==16*Math.abs(a-b)||x[1]!==expected||x[1]<x[0])throw Error("TV");checks++}
return {variants,matchedMarginalChecks:checks};
}
console.log(JSON.stringify(audit(),null,2));
