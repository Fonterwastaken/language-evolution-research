function verify(){
 const masks=[2,4,6,8,10,12,14], all=15;
 const invs=[[],...masks.map(m=>[m]),...masks.flatMap((m,i)=>masks.slice(i+1).map(n=>[m,n]))];
 function parts(C,I){let out=[[C]];for(let i=0;i<I.length;i++){let L=C&I[i],R=C&~I[i];if(!L||!R)continue;let J=I.filter((_,j)=>j!==i);for(let a of parts(L,J))for(let b of parts(R,J))out.push([...a,...b].sort((a,b)=>a-b));}return [...new Map(out.map(a=>[a.join(","),a])).values()];}
 let configs=0,checks=0,witnesses=0;
 for(let P=5;P<=25;P++)for(let Q=1;5*Q<=P;Q++)for(let D of [1,2,4,7])for(let delta=1;delta<=D;delta++)for(let w1=1;w1<=3;w1++)for(let w2=1;w2<=3;w2++)for(let w3=1;w3<=3;w3++){
 if(w3*delta>Math.min(w1,w2)*D)continue;
 configs++;let p=[P-4*Q,Q,Q,2*Q],h=[0,-Q,-Q,2*Q],ts=[D,3*D,4*D+delta],w=[w1,w2,w3];
 function rv(part,t){let R=0,V=0;for(let C of part){let a=0,b=0,c=0;for(let i=0;i<4;i++)if(C&(1<<i)){a+=p[i]*Math.max(2*D*i-t,0);b+=p[i]*Math.max(t-2*D*i,0);c+=h[i];}R+=Math.min(a,b);V+=Math.abs(c);}return [R,V];}
 function assert(x){if(!x)throw Error(JSON.stringify({P,Q,D,delta,w}));}
 for(let I of invs){let ps=parts(all,I),inj=new Set([0,1,2,3].map(i=>I.map(b=>Number(Boolean(b&(1<<i)))).join(""))).size===4;
 let base=0,minR=0;for(let j=0;j<3;j++){let v=ps.map(C=>rv(C,ts[j]));base+=w[j]*Math.min(...v.map(([R,V])=>delta*V+2*R));minR+=w[j]*Math.min(...v.map(a=>a[0]));checks+=v.length;}
 assert(base>=delta*2*Q*(w2+2*w3));if(inj)assert(base>=delta*2*Q*(w1+w2+2*w3));else assert(minR>=Q*w3*delta);
 }
 for(let [I,ps,RR,VV] of [[[6,12],[[1,2,12],[3,12],[1,2,4,8]],0,2*Q*(w1+w2+2*w3)],[[6,12],[[1,2,12],[3,12],[3,12]],Q*w3*delta,2*Q*(w1+w2+w3)],[[2,14],[[1,14],[1,2,12],[1,2,12]],Q*w3*delta,2*Q*(w2+w3)]]){
 let legal=parts(all,I).map(C=>C.join(",")),R=0,V=0;for(let j=0;j<3;j++){assert(legal.includes(ps[j].join(",")));let [a,b]=rv(ps[j],ts[j]);R+=w[j]*a;V+=w[j]*b;}assert(R===RR&&V===VV);witnesses++;}
 }
 return {parameter_configurations:configs,integer_tree_price_evaluations:checks,witness_policies:witnesses,inventories:invs.length,status:"pass",arithmetic:"exact integers (all values within safe integer range)"};
}
console.log(JSON.stringify(verify(),null,2));
