function geometry(){
 let result=[];for(let n=2;n<=12;n++){let counts=new Map();for(let m=0;m<2**n;m++){let k=0;for(let j=0;j<n;j++)k+=(m>>j)&1;let d=k*(n-k);if(k>0&&k<n&&(d<n-1||d>Math.floor(n*n/4)))throw Error("cut count");counts.set(k,(counts.get(k)||0)+1);}
 result.push({n,patterns:2**n,min_nonzero_cut:n-1,max_cut:Math.floor(n*n/4)});}
 let parity=[];for(let p=0;p<2;p++){let masks=Array.from({length:16},(_,i)=>i).filter(i=>[0,1,2,3].reduce((s,j)=>s+((i>>j)&1),0)%2===p);let dist=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)dist.push(masks.filter(m=>((m>>i)&1)!==((m>>j)&1)).length);if(dist.some(x=>x!==4))throw Error("pair distance");let nonconstant=masks.filter(m=>m!==0&&m!==15).length;parity.push({parity:p,denominator:masks.length,pair_disagreements:dist,nonconstant,success_theta_1_4:(1+.25*nonconstant/masks.length)/4});}
 return {status:"pass",result,parity};
}
console.log(JSON.stringify(geometry(),null,2));
