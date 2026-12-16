function robust(){
 const sum=a=>a.reduce((s,x)=>s+x,0),range=n=>Array.from({length:n},(_,i)=>i);
 function comb(a,k){if(k===0)return [[]];return a.flatMap((x,i)=>comb(a.slice(i+1),k-1).map(y=>[x,...y]));}
 function det(A){if(A.length===1)return A[0][0];return sum(A[0].map((x,i)=>x*(-1)**i*det(A.slice(1).map(row=>row.filter((_,j)=>j!==i)))));}
 const active=[];for(let i=0;i<4;i++)for(let v of [-1,1])active.push([...range(4).map(j=>+(j===i)),v]);for(let t of [1,2,3])active.push([...range(4).map(j=>+(j<t)),0]);
 let V=new Map();for(let H of comb(active,3)){let M=[[1,1,1,1,0],...H],A=M.map(r=>r.slice(0,4)),d=det(A);if(!d)continue;let x=range(4).map(i=>det(A.map((row,j)=>row.map((v,k)=>k===i?M[j][4]:v)))/d);if(x.some(v=>Math.abs(v)>1))continue;if(x.some(v=>!Number.isInteger(v)))throw Error("nonintegral sign cell vertex");V.set(x.join(","),x);}
 function parts(C,D){let out=[[C]];for(let i=0;i<D.length;i++){let L=C&D[i],R=C&~D[i];if(!L||!R)continue;let J=D.filter((_,j)=>j!==i);for(let a of parts(L,J))for(let b of parts(R,J))out.push([...a,...b].sort((a,b)=>a-b));}return [...new Map(out.map(a=>[a.join(","),a])).values()];}
 let val=(h,t,P)=>{let s=C=>sum(range(4).filter(i=>C&(1<<i)).map(i=>h[i])),cut=(1<<t)-1;return sum(P.map(C=>Math.abs(s(C))))-Math.abs(s(cut))-Math.abs(s(15^cut));};
 const records=[];
 const cases=[
 {D:[6,10],w:[[1,4,10],[1,2,4,8],[1,6,8]],dual:[[-1,1,-1,1],[-1,1,1,-1]],expected:6},
 {D:[6,12],w:[[1,2,12],[3,12],[1,6,8]],dual:[[-1,-1,1,1],[-1,1,1,-1]],expected:2},
 {D:[10,12],w:[[1,2,12],[3,12],[3,4,8]],dual:[[0,-1,1,0]],expected:4}
 ];
 for(let {D,w,dual,expected} of cases){let P=parts(15,D),opts=[1,2,3].map(t=>P.filter(Q=>Q.every(C=>!(C&((1<<t)-1))||!(C&(15^((1<<t)-1))))));for(let i=0;i<3;i++)if(!opts[i].some(Q=>Q.join(",")===w[i].join(",")))throw Error("illegal witness");let upper=Math.max(...[...V.values()].map(h=>sum(w.map((Q,i)=>val(h,i+1,Q)))));let lower=sum(opts.map((Q,i)=>Math.min(...Q.map(q=>sum(dual.map(h=>val(h,i+1,q)))))));if(upper!==expected||lower!==expected*dual.length)throw Error("certificate gap");records.push({inventory:D,sign_cell_vertices:V.size,optimal_excess_numerator:upper,denominator:12,witness_partitions:w,dual_contrasts:dual,dual_denominator:dual.length,legal_partitions_by_task:opts.map(Q=>Q.length)});}
 return {status:"pass",arithmetic:"exact integer certificate, all sign-cell vertices checked; primal and dual equal",records};
}
console.log(JSON.stringify(robust(),null,2));
