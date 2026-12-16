function check(){
 const X=[0,1,2,3],q=[[[4,4,4,4],[0,8,0,8],[4,4,4,4],[8,0,8,0]],[[3,9,1,3],[1,3,3,9],[3,1,9,3],[9,3,3,1]]],target=[3,6];
 let seed=12345678;function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32;}
 const models=[{name:"two_rules",rules:target,penalty:0},{name:"all_16_flat",rules:Array.from({length:16},(_,i)=>i),penalty:0},{name:"all_16_simplicity",rules:Array.from({length:16},(_,i)=>i),penalty:1}];
 function bit(h,x){return (h>>x)&1}function switches(h){return [0,1,2].filter(x=>bit(h,x)!==bit(h,x+1)).length}
 const out=[];let N=5000;
 for(let arm=0;arm<2;arm++){
  let likelihood=Array.from({length:16},(_,h)=>Array.from({length:8},(_,o)=>X.reduce((s,x)=>s+(bit(h,x)===(o>>2)?q[arm][x][o&3]:0),0)/64));
  let sum=Object.fromEntries(models.map(m=>[m.name,0]));
  for(let t=0;t<2;t++)for(let rep=0;rep<N;rep++){
   let cnt=Array(8).fill(0);
   for(let j=0;j<24;j++){let v=rand(),o=0;while(o<7&&v>=likelihood[target[t]][o])v-=likelihood[target[t]][o++];cnt[o]++}
   for(let m of models){let lp=m.rules.map(h=>-m.penalty*switches(h)+cnt.reduce((s,k,o)=>k?s+k*Math.log(likelihood[h][o]):s,0)),max=Math.max(...lp),w=lp.map(x=>Math.exp(x-max)),z=w.reduce((s,x)=>s+x,0);
    for(let x of [0,2]){let pr=w.reduce((s,v,i)=>s+v*bit(m.rules[i],x),0)/z;let choose=pr>.5+1e-12?1:pr<.5-1e-12?0:.5;sum[m.name]+=(bit(target[t],x)?choose:1-choose)/2;}
   }
  }
  out.push({arm,simulated_sessions:2*N,conflict_accuracy:Object.fromEntries(Object.entries(sum).map(([k,v])=>[k,v/(2*N)]))});
 }
 return {status:"pass",scope:"Synthetic Bayesian learner sensitivity, not human data; complete candidate truth tables on counts 1–4, no extrapolation claims",trials:24,seed:12345678,results:out};
}
console.log(JSON.stringify(check(),null,2));
