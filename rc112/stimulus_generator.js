function rng(seed){return ()=>{seed|=0;seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}}
function stimuli(){
 const rnd=rng(112117),shuffle=x=>{let a=x.slice();for(let i=a.length-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;};
 let sessions=[];
 for(let target=0;target<4;target++)for(let foil=0;foil<4;foil++)if(target!==foil)for(let same of [true,false]){
  let rest=[0,1,2,3].filter(i=>i!==target&&i!==foil),pairs=same?[[target,foil],rest]:[[target,rest[0]],[foil,rest[1]]];pairs=shuffle(pairs).map(shuffle);
  let training=[];for(let t=0;t<24;t++){let bits=Array.from({length:4},()=>+(rnd()<.5)),cue=pairs.map(([i,j])=>bits[i]===bits[j]?bits[i]:+(rnd()<.5));training.push({trial:t+1,visible_cues:cue,hidden_truth:bits[target],hidden_counts:bits.map(v=>v?3:1)});}
  let tests=shuffle(Array.from({length:16},(_,m)=>{let bits=Array.from({length:4},(_,i)=>(m>>i)&1);return {visible_counts:bits.map(v=>v?4:0),truth:bits[target],conflict:bits[target]!==bits[foil]}}));
  if(tests.filter(x=>x.conflict).length!==8||tests.reduce((s,x)=>s+x.truth,0)!==8)throw Error("test balance");
  sessions.push({target,foil,same,pairs,training,tests});
 }
 return {seed:112117,synthetic:true,sessions};
}
console.log(JSON.stringify(stimuli(),null,2));
