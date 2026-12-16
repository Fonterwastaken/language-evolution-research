function verify(){
 const choose=(n,k)=>{if(k<0||k>n)return 0n;k=Math.min(k,n-k);let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-k+i)/BigInt(i);return z;};
 let binomial=0,cube=0;
 for(let n=1;n<=256;n++){let m=n-1,s=0n;for(let k=0;k<=m;k++){let v=2*k-m,p=v===0?2n:Math.abs(v)===1?1n:0n;s+=choose(m,k)*p;}if(s!==2n*choose(m,Math.floor(m/2)))throw Error("binomial");let ab=0n;for(let k=0;k<=n;k++)ab+=choose(n,k)*BigInt(Math.abs(2*k-n));if(ab!==2n*BigInt(n)*choose(m,Math.floor(m/2)))throw Error("absolute majority");binomial+=2;}
 for(let n=1;n<=12;n++){let N=1<<n,cs=Array(n).fill(0n);for(let x=0;x<N;x++){let signs=Array.from({length:n},(_,i)=>(x>>i)&1?1:-1),M=Math.sign(signs.reduce((a,b)=>a+b,0));for(let i=0;i<n;i++)cs[i]+=BigInt(signs[i]*M);}for(let a of cs){if(a!==2n*choose(n-1,Math.floor((n-1)/2)))throw Error("cube");cube++;}}
 let state=1362026;const rand=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/2**32*n);};
 let cases=0,pairs=0,maxOld=0,maxNew=0;
 function tree(m,d){return !d||rand(5)===0?null:[rand(m),tree(m,d-1),tree(m,d-1)];}
 function trace(t,x,P){let out=[];while(t){let [q,l,h]=t,b=P[q][x];out.push(q+":"+b);t=b?h:l;}return out.join(",");}
 function prune(t,S,P){if(!t)return null;let [q,l,h]=t,L=S.filter(x=>!P[q][x]),H=S.filter(x=>P[q][x]);if(!L.length)return prune(h,H,P);if(!H.length)return prune(l,L,P);return [q,prune(l,L,P),prune(h,H,P)];}
 function depth(t){return !t?0:1+Math.max(depth(t[1]),depth(t[2]));}
 function legal(t,S,P,A){if(!t)return true;let [q,l,h]=t;if(!A.includes(q))return false;let L=S.filter(x=>!P[q][x]),H=S.filter(x=>P[q][x]),B=A.filter(i=>i!==q);return L.length&&H.length&&legal(l,L,P,B)&&legal(h,H,P,B);}
 for(let i=0;i<2400;i++){let n=2+rand(11),m=1+rand(7),S=Array.from({length:n},(_,x)=>x),A=Array.from({length:m},(_,x)=>x),P=A.map(()=>S.map(()=>rand(2))),t=tree(m,2+rand(8)),u=prune(t,S,P);let a=S.map(x=>trace(t,x,P)),b=S.map(x=>trace(u,x,P));for(let x of S)for(let y of S){if((a[x]===a[y])!==(b[x]===b[y]))throw Error("partition");pairs++;}if(depth(u)>m||depth(u)>n-1||!legal(u,S,P,A))throw Error("normalization");cases++;maxOld=Math.max(maxOld,depth(t));maxNew=Math.max(maxNew,depth(u));}
 return {status:"pass",majority_exact_binomial_equalities:binomial,majority_exhaustive_cube_coordinate_checks:cube,pruning_tree_fixtures:cases,pruning_pair_partition_checks:pairs,maximum_original_depth:maxOld,maximum_pruned_depth:maxNew,arithmetic:"BigInt for all majority equalities; exact Boolean comparisons for pruning",scope:"Internal regression, not Lean compilation or independent review."};
}
console.log(JSON.stringify(verify(),null,2));
