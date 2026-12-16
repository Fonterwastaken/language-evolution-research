function verifyArchitectures(){
 const masks=[2,4,6,8,10,12,14],invs=[[],...masks.map(m=>[m]),...masks.flatMap((m,i)=>masks.slice(i+1).map(n=>[m,n]))];
 function parts(C,I){let out=[[C]];for(let i=0;i<I.length;i++){let L=C&I[i],R=C&~I[i];if(!L||!R)continue;let J=I.filter((_,j)=>j!==i);for(let a of parts(L,J))for(let b of parts(R,J))out.push([...a,...b].sort((a,b)=>a-b));}return [...new Map(out.map(a=>[a.join(","),a])).values()];}
 let configs=0,architectureChecks=0;
 for(let P=5;P<=25;P++)for(let Q=1;5*Q<=P;Q++)for(let D of [2,4,7])for(let delta=1;delta<D;delta++)for(let w1=1;w1<=3;w1++)for(let w2=1;w2<=3;w2++)for(let w3=1;w3<=3;w3++){
 if(w3*delta>=Math.min(w1,w2)*D)continue;
 configs++;let p=[P-4*Q,Q,Q,2*Q],h=[0,-Q,-Q,2*Q],ts=[D,3*D,4*D+delta],w=[w1,w2,w3],low=[],entry=[];
 function rv(part,t){let R=0,V=0;for(let C of part){let a=0,b=0,c=0;for(let i=0;i<4;i++)if(C&(1<<i)){a+=p[i]*Math.max(2*D*i-t,0);b+=p[i]*Math.max(t-2*D*i,0);c+=h[i];}R+=Math.min(a,b);V+=Math.abs(c);}return [R,V];}
 for(let I of invs){let ps=parts(15,I),R=0,V=0,A=0;for(let j=0;j<3;j++){let v=ps.map(C=>rv(C,ts[j]));let minR=Math.min(...v.map(x=>x[0]));R+=w[j]*minR;V+=w[j]*Math.min(...v.filter(x=>x[0]===minR).map(x=>x[1]));A+=w[j]*Math.min(...v.map(([r,s])=>delta*s+2*r));} 
 if(R===0&&A===delta*2*Q*(w1+w2+2*w3)){if(V!==2*Q*(w1+w2+2*w3))throw Error("zero endpoint");low.push(I.join(","));}
 if(R===Q*w3*delta&&V===2*Q*(w2+w3))entry.push(I.join(","));
 architectureChecks++;
 }
 if(low.sort().join(";")!=="10,12;6,12"||entry.sort().join(";")!=="12,14;2,14")throw Error(JSON.stringify({P,Q,D,delta,w,low,entry}));
 }
 return {parameter_configurations:configs,inventory_classifications:architectureChecks,optimal_before_jump:["6,12","10,12"],optimal_at_jump:["2,14","12,14"],status:"pass"};
}
console.log(JSON.stringify(verifyArchitectures(),null,2));
