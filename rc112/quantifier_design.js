function quantifier(){
 const X=[0,1,2,3],f=x=>+(x<=1),g=x=>+(x===1||x===2),b=z=>z%2,c=z=>Math.floor(z/2),swap=z=>2*b(z)+c(z);
 const same=(x,z)=>f(x)===g(x)?(b(z)===f(x)?8:0):4;
 const sep=(x,z)=>(b(z)===f(x)?3:1)*(c(z)===g(x)?3:1);
 const sum=a=>a.reduce((s,v)=>s+v,0),joint=(Q,h,z,y)=>sum(X.map(x=>h(x)===y?Q(x,z):0));
 for(let x of X){if(sum(X.map(z=>same(x,z)))!==16||sum(X.map(z=>sep(x,z)))!==16)throw Error("row");}
 for(let z of X)for(let y of [0,1]){if(joint(same,f,z,y)!==joint(same,g,z,y)||joint(same,f,z,y)!==joint(sep,f,z,y)||joint(same,g,z,y)!==joint(sep,g,swap(z),y))throw Error("matching");}
 let tv=Q=>sum(X.flatMap(z=>[0,1].map(y=>Math.abs(joint(Q,f,z,y)-joint(Q,g,z,y))))),max=Q=>sum(X.flatMap(z=>[0,1].map(y=>Math.max(joint(Q,f,z,y),joint(Q,g,z,y)))));
 if(tv(same)!==0||tv(sep)!==32||max(same)!==64||max(sep)!==80)throw Error("TV");
 let dp=new Map([[0,1n]]),bench=[];for(let n=1;n<=32;n++){let next=new Map();for(let [s,v] of dp)for(let [d,w] of [[0,4n],[1,3n],[-1,1n]])next.set(s+d,(next.get(s+d)||0n)+w*v);dp=next;if([1,4,8,12,16,24,32].includes(n)){let den=2n*8n**BigInt(n),err=0n;for(let [s,v] of dp)if(s<0)err+=2n*v;else if(s===0)err+=v;bench.push({trials:n,accuracy_numerator:String(den-err),accuracy_denominator:String(den),separated_accuracy:Number(den-err)/Number(den),same_accuracy:.5});}}
 return {status:"pass",scenes:[1,2,3,4],truth_tables:[X.map(f),X.map(g)],channel_denominator:16,same_matrix:X.map(x=>X.map(z=>same(x,z))),separated_matrix:X.map(x=>X.map(z=>sep(x,z))),joint_l1_denominator:128,l1_numerators:[tv(same),tv(sep)],bayes_numerators:[max(same),max(sep)],benchmarks:bench};
}
console.log(JSON.stringify(quantifier(),null,2));
