"use strict";
function noGoAudit(){
 const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};let results=[];
 for(let n of [4,6,8,10]){let m=n/2,all=2**n-1,cases=0,checks=0;for(let g=0;g<=all;g++){if(pop(g)!==m||g>(all^g))continue;for(let f=0;f<=all;f++){let a=pop(f&g),b=pop(f&(all^g));
 // tau=1/3; posterior mean in each block = (5a+b)/(6m) or reverse; J=(a-b)^2/(9m^2)
 let p=5*a+b,q=a+5*b;let num=(p-q)**2,den=4*(6*m)**2;
 if(num*9>den||((num*9===den)!==(f===g||f===(all^g))))throw Error("optimum");
 checks++;
 }cases++}results.push({n,balancedPartitions:cases,hypothesisChecks:checks,exactMaximum:[1,9],diagonal:[5,3*n]});}
 return results;
}
console.log(JSON.stringify(noGoAudit(),null,2));
