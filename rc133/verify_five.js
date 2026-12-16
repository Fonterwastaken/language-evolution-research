function verifyFive(){
 const p=5,N=p*p,points=Array.from({length:N},(_,i)=>[i%p,Math.floor(i/p)]),mod=x=>((x%p)+p)%p,enc=(x,y)=>mod(x)+p*mod(y),sub=(a,b)=>enc(points[a][0]-points[b][0],points[a][1]-points[b][1]),add=(a,b)=>enc(points[a][0]+points[b][0],points[a][1]+points[b][1]),dot=(a,b)=>mod(points[a][0]*points[b][0]+points[a][1]*points[b][1]);
 let seed=1322026;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)};
 let matrices=[[0,0,0,0],[1,0,0,0],[1,2,2,4],[0,0,1,3],[1,0,0,1],[1,2,3,4],[0,1,4,0]];
 while(matrices.length<40){let a=Array.from({length:4},()=>rand(p));if(!matrices.some(b=>a.join()===b.join()))matrices.push(a)}
 const gcd=(a,b)=>{while(b){let c=a%b;a=b;b=c}return a},lcm=(a,b)=>a/gcd(a,b)*b;
 const zero=()=>Array(p).fill(0n);
 function eq(a,b){return a.slice(0,p-1).every((x,i)=>x-a[p-1]===b[i]-b[p-1])}
 let cases=0,comparisons=0,zeros=0,nontrivial=0,rankCases={0:0,1:0,2:0};
 for(let A of matrices){
  let map=points.map(([x,y])=>enc(A[0]*x+A[1]*y,A[2]*x+A[3]*y));
  let trans=points.map(([x,y])=>enc(A[0]*x+A[2]*y,A[1]*x+A[3]*y));
  let image=[...new Set(map)],rank=image.length===1?0:image.length===p?1:2,cosets=[],seen=new Set();
  for(let y=0;y<N;y++)if(!seen.has(y)){let C=image.map(v=>add(y,v));C.forEach(e=>seen.add(e));cosets.push(C)}
  for(let fixture=0;fixture<4;fixture++){
   let w=Array.from({length:N},(_,i)=>BigInt(fixture===0?(i===0?1:0):fixture===1?(i%4===0?1+rand(9):0):fixture===2?1+rand(9):rand(9)));
   if(w.every(x=>x===0n))w[0]=1n;
   let W=w.reduce((a,b)=>a+b,0n),Z=points.map((_,y)=>map.reduce((s,v)=>s+w[sub(y,v)],0n)),CW=cosets.map(C=>C.reduce((s,e)=>s+w[e],0n));
   let L=[...Z,...CW].filter(x=>x>0n).reduce(lcm,1n);
   zeros+=Z.filter(x=>x===0n).length;rankCases[rank]++;cases++;
   let K=points.map((_,v)=>points.reduce((s,_,y)=>Z[y]===0n?s:s+w[y]*w[sub(y,map[v])]*(L/Z[y]),0n));
   if(K.reduce((a,b)=>a+b,0n)!==W*L)throw Error("actual kernel not normalized");
   for(let ell=0;ell<N;ell++){
    let direct=zero(),energy=zero(),syndrome=zero();
    for(let v=0;v<N;v++)direct[dot(ell,v)]+=K[v];
    for(let y=0;y<N;y++)if(Z[y]>0n){
     let mass=zero();for(let x=0;x<N;x++)mass[dot(ell,x)]+=w[sub(y,map[x])];
     for(let i=0;i<p;i++)for(let j=0;j<p;j++)energy[mod(j-i)]+=mass[i]*mass[j]*(L/Z[y]);
    }
    let lift=trans.indexOf(ell);
    if(lift>=0){
     for(let j=0;j<cosets.length;j++)if(CW[j]>0n)for(let e of cosets[j])for(let f of cosets[j])syndrome[dot(lift,sub(e,f))]+=w[e]*w[f]*(L/CW[j]);
    }else{
     if(!eq(direct,zero()))throw Error("invisible character");
    }
    if(!eq(direct.map(x=>BigInt(N)*x),energy)||!eq(direct,syndrome))throw Error(JSON.stringify({A,fixture,ell}));
    if(ell!==0&&lift>=0&&!eq(direct,zero()))nontrivial++;
    comparisons++;
   }
  }
 }
 return {status:"pass",field:5,source_dimension:2,observation_dimension:2,matrices:matrices.length,noise_fixtures:cases,rank_cases:rankCases,exact_character_comparisons:comparisons,zero_likelihood_columns:zeros,nonzero_visible_nontrivial_modes:nontrivial,methods:["actual Bayes kernel Fourier transform","quotient-free spectral energy","syndrome-conditioned character moments"],arithmetic:"BigInt common denominator; exact reduction modulo 1+z+z^2+z^3+z^4"};
}
console.log(JSON.stringify(verifyFive(),null,2));
