"use strict";
function check(){
const bin=(n,k)=>k<0||k>n?0:k===0?1:bin(n-1,k-1)+bin(n-1,k);
const expected={3:{"0,0,0":[0,15],"12,12,4":[1,7,8,14],"12,12,36":[2,4,11,13],"48,0,16":[3,12],"0,0,64":[5,10],"0,48,0":[6,9]},4:{"0,0,0,0":[0,31],"16,24,16,4":[1,15,16,30],"64,0,64,64":[2,8,23,29],"144,24,16,36":[3,7,24,28],"0,96,0,144":[4,27],"16,24,16,196":[5,11,20,26],"64,96,64,16":[6,12,19,25],"16,24,144,36":[9,13,18,22],"0,0,0,256":[10,21],"0,96,0,16":[14,17]}};
for(const n of [3,4]){let groups={};for(let f=0;f<2**(n+1);f++){let W=[];for(let j=1;j<=n;j++){let v=0;for(let k=0;k<=n;k++){let K=0;for(let l=0;l<=j;l++)K+=(-1)**l*bin(j,l)*bin(n-j,k-l);v+=((f>>k&1)?1:-1)*K}W.push(bin(n,j)*v*v)}(groups[W.join(",")]??=[]).push(f)}if(JSON.stringify(groups)!==JSON.stringify(expected[n]))throw Error("coefficient groups")}
const A=[144,24,16,36],B=[64,96,64,16],C=[0,0,0,256],D=[16,24,16,196];if(D.some((x,i)=>4*x!==B[i]+3*C[i]))throw Error("tie");
const poly=(c,n,d)=>c.reduce((s,v,j)=>s+BigInt(v)*n**BigInt(j)*d**BigInt(c.length-1-j),0n);
const brackets=[{name:"alpha",pol:[20,-18,-12,5],left:[4,5],right:[17,20]},{name:"beta",pol:[4,6,4,-15],left:[19,20],right:[49,50]}];for(let z of brackets){if(poly(z.pol,...z.left.map(BigInt))<=0n||poly(z.pol,...z.right.map(BigInt))>=0n)throw Error("root bracket")}
let checks=0;for(let u=1n;u<1000n;u++){let v=1000n;let R=Object.keys(expected[4]).map(x=>poly(x.split(",").map(Number),u,v));let E=[A,B,C].map(x=>poly(x,u,v));let max=a=>a.reduce((x,y)=>x>y?x:y);if(max(R)!==max(E))throw Error("envelope");let S=Object.keys(expected[3]).map(x=>poly(x.split(",").map(Number),u,v));if(max(S)!==poly([48,0,16],u,v)||S.filter(x=>x===max(S)).length!==1)throw Error("three");checks+=R.length+S.length;}
return {classes:expected,brackets,exactRationalDiagnosticChecks:checks,analyticProof:"PHASES.md",status:"pass"};
}
console.log(JSON.stringify(check(),null,2));
