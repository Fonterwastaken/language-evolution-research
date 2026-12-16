function verify(){
 const sc=[0,1,2,3],bits=[2,4,6,8,10,12,14],bit=(b,x)=>(b>>x)&1;
 const canonical=b=>b%2?15-b:b;
 function trees(S,I,d){let out=[null];if(!d)return out;for(let b of I){let L=S.filter(x=>!bit(b,x)),H=S.filter(x=>bit(b,x));if(!L.length||!H.length)continue;let J=I.filter(x=>x!==b);for(let l of trees(L,J,d-1))for(let h of trees(H,J,d-1))out.push([b,l,h]);}return out;}
 function parts(t,S){if(!t)return [S];let [b,l,h]=t;return [...parts(l,S.filter(x=>!bit(b,x))),...parts(h,S.filter(x=>bit(b,x)))];}
 const key=t=>JSON.stringify(parts(t,sc).sort((a,b)=>a[0]-b[0]));
 let pairs=0,rawTrees=0,canonicalTrees=0,partitions=0,classes=new Set(),distinctMasks=new Set();
 for(let a=0;a<16;a++)for(let b=0;b<16;b++){
   let I=bits.filter(x=>x===canonical(a)||x===canonical(b));classes.add(JSON.stringify(I));let raw=trees(sc,[a,b],2),canon=trees(sc,I,2),A=new Set(raw.map(key)),B=new Set(canon.map(key));
   if(A.size!==B.size||[...A].some(x=>!B.has(x)))throw Error("catalogue equivalence "+a+","+b);
   for(let p of A)distinctMasks.add(p);
   pairs++;rawTrees+=raw.length;canonicalTrees+=canon.length;partitions+=A.size;
 }
 if(classes.size!==29)throw Error("inventory count");
 return {status:"pass",raw_ordered_inventory_pairs:pairs,canonical_inventory_classes:classes.size,raw_tree_instances:rawTrees,canonical_tree_instances:canonicalTrees,inventory_partition_comparisons:partitions,distinct_scene_partitions:distinctMasks.size,scope:"Exact finite catalogue equivalence; does not compile Lean or establish arbitrary-policy normalization."};
}
console.log(JSON.stringify(verify(),null,2));
