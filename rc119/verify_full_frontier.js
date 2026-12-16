function verifyFull(){
 const masks=[2,4,6,8,10,12,14],invs=[[],...masks.map(m=>[m]),...masks.flatMap((m,i)=>masks.slice(i+1).map(n=>[m,n]))];
 function parts(C,I){let out=[[C]];for(let i=0;i<I.length;i++){let L=C&I[i],R=C&~I[i];if(!L||!R)continue;let J=I.filter((_,j)=>j!==i);for(let a of parts(L,J))for(let b of parts(R,J))out.push([...a,...b].sort((a,b)=>a-b));}return [...new Map(out.map(a=>[a.join(","),a])).values()];}
 let configs=0,checks=0,witnesses=0,strictKinks=0;
 const catalog=invs.map(I=>({I,ps:parts(15,I)}));
 for(let P=5;P<=25;P++)for(let Q=1;5*Q<=P;Q++)for(let D of [1,2,4,7])for(let delta=1;delta<=D;delta++)for(let w1=1;w1<=3;w1++)for(let w2=1;w2<=3;w2++)for(let w3=1;w3<=3;w3++){
 if(w3*delta>Math.min(w1,w2)*D)continue;
 configs++;let p=[P-4*Q,Q,Q,2*Q],h=[0,-Q,-Q,2*Q],ts=[D,3*D,4*D+delta],w=[w1,w2,w3],C=Math.min(2*D+2*delta,4*D-2*delta),g=C-delta;
 if(g>D)strictKinks++;
 function rv(part,t){let R=0,V=0;for(let C of part){let a=0,b=0,c=0;for(let i=0;i<4;i++)if(C&(1<<i)){a+=p[i]*Math.max(2*D*i-t,0);b+=p[i]*Math.max(t-2*D*i,0);c+=h[i];}R+=Math.min(a,b);V+=Math.abs(c);}return [R,V];}
 function assert(x,label){if(!x)throw Error(JSON.stringify({label,P,Q,D,delta,w}));}
 for(let {I,ps} of catalog)for(let j=0;j<3;j++)for(let part of ps){
 const [R,V]=rv(part,ts[j]);
 // R units 1/(6DP), V units 1/P. Two global supporting lines:
 // D*V + 2R >= at t2 2QD, at t3 2Q(D+delta).
 // g*V + 2R >= at t2 2QD, at t3 2QC.
 assert(D*V+2*R>=[0,2*Q*D,2*Q*(D+delta)][j],"middle support");
 assert(g*V+2*R>=[0,2*Q*D,2*Q*C][j],"last support");
 checks++;
 }
 let I=catalog.find(x=>x.I.join(",")==="2,14"), legal=new Set(I.ps.map(C=>C.join(",")));
 // R and V numerators include price weights, common denominator sum weights.
 const B0=Q*w3*delta,B1=B0+Q*w2*D,B2=B1+Q*w3*g;
 for(let [ps,R0,V0] of [
 [[[1,14],[1,2,12],[1,2,12]],B0,2*Q*(w2+w3)],
 [[[1,14],[1,14],[1,2,12]],B1,2*Q*w3],
 [[[1,14],[1,14],[1,14]],B2,0]]){
 let R=0,V=0;for(let j=0;j<3;j++){assert(legal.has(ps[j].join(",")),"legal");let [a,b]=rv(ps[j],ts[j]);R+=w[j]*a;V+=w[j]*b;}assert(R===R0&&V===V0,"witness");witnesses++;}
 }
 return {status:"pass",parameter_configurations:configs,integer_tree_price_evaluations:checks,endpoint_witnesses:witnesses,strict_second_kink_configurations:strictKinks,arithmetic:"exact integers, all products within safe integer range"};
}
console.log(JSON.stringify(verifyFull(),null,2));
