function plan(){
 const z=1.959963984540054+0.8416212335729143, rows=[];
 for(let e of [0,.025,.05,.1,.15])for(let t of [1,2,3,4]){let l=(1-2*e)**4/2,delta=l**t,v=.5-delta**2/4;rows.push({noise:e,generations:t,mode:l,expected_difference:delta,variance_per_chain:v,normal_n_per_arm:Math.ceil(2*v*z*z/(delta**2))});}
 // C: exact integer weighted regret and paid-read count. Scores 0,2,4,6; prices 1,3,5, scale R=1/72 H=1/12.
 const masks=[2,4,6,8,10,12,14],inv=[[],...masks.map(m=>[m]),...masks.flatMap((m,i)=>masks.slice(i+1).map(n=>[m,n]))];
 function trees(C,I,paid){let out=[{cells:[C],h:0}];for(let i=0;i<I.length;i++){let L=C&I[i],R=C&~I[i];if(!L||!R)continue;let J=I.filter((_,j)=>j!==i);for(let a of trees(L,J,true))for(let b of trees(R,J,true))out.push({cells:[...a.cells,...b.cells],h:a.h+b.h+(paid?pop(C):0)});}return out;}
 function pop(x){let n=0;while(x){n+=x&1;x>>=1;}return n;}
 function reg(P,t){let s=0;for(let C of P){let a=0,b=0;for(let i=0;i<4;i++)if(C&(1<<i)){a+=Math.max(2*i-t,0);b+=Math.max(t-2*i,0);}s+=Math.min(a,b);}return s;}
 let fee=[];for(let [n,d] of [[1,48],[1,24],[1,12]]){let rec=inv.map(I=>{let ts=trees(15,I,false),cost=0;for(let t of [1,3,5])cost+=Math.min(...ts.map(T=>d*reg(T.cells,t)+6*n*T.h));return {I,cost};});let best=Math.min(...rec.map(x=>x.cost));fee.push({fee:[n,d],cost_numerator:best,cost_denominator:72*d,optimal_inventories:rec.filter(x=>x.cost===best).map(x=>x.I)});}
 return {transmission:rows,architecture:fee,notes:"Normal approximation planning under ideal posterior-resampling model, not human effect or finalized power. C exact enumerated fee objective, R=integer/72, H=integer/12."};
}
console.log(JSON.stringify(plan(),null,2));
