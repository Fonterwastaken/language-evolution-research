"use strict";
function audit(){
const masks=Array.from({length:16},(_,i)=>i), f=3,g=6,x=[[1,0],[1,1],[0,1],[0,0]];
const K0=x.map(([a,b])=>Array.from({length:4},(_,j)=>a===b?(j>>1===a?8:0):4));
const K1=x.map(([a,b])=>Array.from({length:4},(_,j)=>((j>>1)===a?3:1)*((j&1)===b?3:1)));
const law=(K,m)=>Array.from({length:8},(_,j)=>K.reduce((s,row,k)=>s+(((m>>k)&1)===(j&1)?row[j>>1]:0),0));
const chans=[K0,K1].map(K=>{let L=masks.map(m=>law(K,m)), classes={};for(let m of masks){if(L[m].reduce((a,b)=>a+b,0)!==64)throw Error("law");(classes[L[m].join(",")]??=[]).push(m)}return {K,L,classes:Object.values(classes)}});
const pop=n=>{let c=0;while(n){n&=n-1;c++}return c};
function bench(L,prior,n){
 let a=new Map([[prior.map(()=>1n).join(","),1n]]);
 for(let j=0;j<n;j++){
 let b=new Map;
 for(let [s,c] of a){let p=s.split(",").map(BigInt);for(let z=0;z<8;z++){let k=p.map((v,i)=>v*BigInt(L[prior[i]][z]));if(k.every(v=>!v))continue;let key=k.join(",");b.set(key,(b.get(key)||0n)+c)}}
 a=b;
 }
 let out=prior.map(()=>Array(4).fill(0n)),mass=prior.map(()=>0n); const den=2n*64n**BigInt(n);
 for(let [s,c] of a){
 let p=s.split(",").map(BigInt);for(let i=0;i<prior.length;i++)mass[i]+=c*p[i];
 for(let k=0;k<4;k++){
 let y=0n,z=0n;
 for(let i=0;i<prior.length;i++){if(prior[i]>>k&1)y+=p[i];else z+=p[i]}
 for(let i=0;i<prior.length;i++){let d=(prior[i]>>k&1)?y-z:z-y;out[i][k]+=c*p[i]*(d>0n?2n:d===0n?1n:0n)}
 }
 }
 if(mass.some(v=>2n*v!==den))throw Error("probability mass");
 return {n,likelihoodClasses:a.size,denominator:String(den),targets:[f,g].map(m=>{let i=prior.indexOf(m);return {mask:m,byCountNumerators:out[i].map(String),conflict:Number(out[i][0]+out[i][2])/Number(2n*den),allCounts:Number(out[i].reduce((s,v)=>s+v,0n))/Number(4n*den)}})};
}
let priors=[["two",[f,g]],["balanced",masks.filter(m=>pop(m)===2)],["all",masks]];
return chans.map(({K,L,classes},i)=>{
let min=Infinity,zero=0,pairs=0;
for(let a=0;a<16;a++)for(let b=a+1;b<16;b++){let d=L[a].reduce((s,v,j)=>s+Math.abs(v-L[b][j]),0);if(d===0)zero++;else min=Math.min(min,d);pairs++}
let tv=L[f].reduce((s,v,j)=>s+Math.abs(v-L[g][j]),0);
if(tv!==(i?32:0)||classes.length!==(i?16:11))throw Error("identification");
const known=[f,g].map(m=>[0,1,2,3].reduce((s,j)=>s+Math.max(L[m][2*j],L[m][2*j+1]),0));if(known.some(v=>v!==48))throw Error("calibration");
return {channel:i?"separated":"same-block",K,conditionalDenominator:16,labelledLaws:L,labelledDenominator:64,classes,pairComparisons:pairs,indistinguishablePairs:zero,minPositiveTV:[min,128],pairTV:[tv,128],knownRuleAccNumerators:known,benchmarks:priors.map(([name,prior])=>({name,prior,results:[1,4,8].map(n=>bench(L,prior,n))}))};
});
}
console.log(JSON.stringify(audit(),null,2));
