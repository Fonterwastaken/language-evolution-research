"use strict";
function directAudit(){
 const bin=(n,k)=>k<0||k>n?0:k===0?1:bin(n-1,k-1)+bin(n-1,k);
 const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
 const pow=(a,n)=>{let b=[1n];while(n--)b=mul(b,a);return b};
 const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
 const out=[];
 for(let d=2;d<=8;d++){
 const n=2**d,c=Array.from({length:d+1},(_,k)=>bin(d,k));
 const trans=Array.from({length:d+1},()=>Array.from({length:d+1},()=>Array(d+1).fill(0n)));
 const flip=Array.from({length:d+1},(_,h)=>mul(pow([1n,1n],d-h),pow([1n,-1n],h)));
 for(let j=0;j<=d;j++)for(let x=0;x<n;x++){
 let k=pop(x),h=pop(x^((1<<j)-1));for(let l=0;l<=d;l++)trans[j][k][l]+=flip[h][l];
 }
 let optAtOne=[],bestOne=-1n,checks=0,parityChecks=0;
 for(let f=0;f<2**(d+1);f++){
 const truth=Array.from({length:d+1},(_,k)=>(f>>k)&1);
 const mu=BigInt(c.reduce((s,v,k)=>s+v*truth[k],0));
 let actual=Array(2*d+1).fill(0n);
 for(let j=0;j<=d;j++){
 let q=Array(d+1).fill(0n);for(let k=0;k<=d;k++)if(truth[k])for(let l=0;l<=d;l++)q[l]+=trans[j][k][l];q[0]-=mu;
 let z=mul(q,q);for(let l=0;l<z.length;l++)actual[l]+=BigInt(c[j])*z[l];
 }
 let spectral=Array(2*d+1).fill(0n);
 for(let j=1;j<=d;j++){
 let a=0n;for(let k=0;k<=d;k++){let v=0;for(let l=0;l<=j;l++)v+=(-1)**l*bin(j,l)*bin(d-j,k-l);a+=BigInt((2*truth[k]-1)*v);}
 spectral[2*j]=BigInt(c[j])*a*a;
 }
 for(let l=0;l<=2*d;l++){if(4n*actual[l]!==BigInt(n)*spectral[l])throw Error("physical coefficient mismatch "+[d,f,l]);checks++}
 if(actual[0]!==0n||actual.some((v,i)=>i%2===1&&v!==0n))throw Error("unexpected odd coefficient");parityChecks++;
 let val=actual.reduce((s,x)=>s+x,0n);
 if(val>bestOne){bestOne=val;optAtOne=[f]}else if(val===bestOne)optAtOne.push(f);
 }
 out.push({d,rules:2**(d+1),coefficientEqualities:checks,evenPolynomialChecks:parityChecks,optimalAtNoiselessEndpoint:optAtOne,maximumAtOne:{numerator:String(bestOne),denominator:String(BigInt(n)**3n)}});
 }
 return {method:"symbolic integer polynomials in rho; direct bit-flip probabilities vs independent Fourier coefficient formula",dimensions:out,totalCoefficientEqualities:out.reduce((s,x)=>s+x.coefficientEqualities,0),totalRules:out.reduce((s,x)=>s+x.rules,0),status:"pass"};
}
console.log(JSON.stringify(directAudit(),null,2));
