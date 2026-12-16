function robust(){
 function success(n,theta){let p=[1];for(let i=0;i<n;i++){let q=Array(p.length+2).fill(0);for(let j=0;j<p.length;j++){q[j]+=p[j]*(1-theta)/4;q[j+1]+=p[j]/2;q[j+2]+=p[j]*(1+theta)/4;}p=q;}return p.slice(n+1).reduce((s,x)=>s+x,0)+p[n]/2;}
 const rows=[];for(let a of [0,.05,.1,.2,.3,.4,.5])for(let b of [0,.05,.1]){let t=.5*(1-2*a)*(1-2*b);for(let n of [8,12,24,32])rows.push({cue_flip:a,label_flip:b,trials:n,effective_theta:t,known_label_accuracy:(1+t)/2,ambiguous:.5,separated:success(n,t)});}
 return {status:"pass",rows,scope:"Sensitivity of the ideal two-candidate model under common independent symmetric extra cue and label flips. Not empirical human effects."};
}
console.log(JSON.stringify(robust(),null,2));
