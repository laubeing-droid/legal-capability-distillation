// Sidecar for LCA's seven labels. No edits to the existing teacher or worker.
import { createInterface } from "node:readline";

export const labels = ["O","B-PER","I-PER","B-ORG","I-ORG","B-address","I-address"] as const;

export function decodeS1(
  scores: ArrayLike<number>, ids: ArrayLike<number>, mask: ArrayLike<number>,
  tau: number,
) {
  const n = ids.length;
  if (n < 2 || n > 512 || n !== mask.length || scores.length !== 7*n ||
      !Number.isFinite(tau) || tau <= 0) throw Error("invalid S1 tensor");
  const back = new Uint8Array(7*n);
  const positions: number[] = [];
  const margins = Array<number>(n).fill(NaN), entropies = Array<number>(n).fill(NaN);
  const path = Array<number>(n).fill(0);
  let previous = [0,...Array(6).fill(-Infinity)];
  for(let t=0; t<n; t++) {
    if(mask[t]===0 || ids[t]===101 || ids[t]===102 || ids[t]===0) continue;
    if(mask[t]!==1 || !Number.isInteger(ids[t]) || ids[t]<1 || ids[t]>=21128)
      throw Error("invalid input");
    positions.push(t);
    const next = Array<number>(7).fill(-Infinity);
    const row = Array.from({length:7},(_,j)=>scores[t*7+j]/tau);
    if(!row.every(Number.isFinite)) throw Error("nonfinite emission");
    for(let j=0;j<7;j++){
      for(let k=0;k<7;k++){
        if(j!==0 && j%2===0 && k!==j && k!==j-1) continue;
        const v = previous[k] + row[j];
        // Smallest predecessor and then smallest final label on ties.
        if(v>next[j]) {next[j]=v; back[t*7+j]=k;}
      }
    }
    previous=next;
    const max=Math.max(...row);
    const e=row.map(x=>Math.exp(x-max));
    const sum=e.reduce((a,b)=>a+b,0);
    const p=e.map(x=>x/sum).sort((a,b)=>b-a);
    margins[t]=p[0]-p[1];
    entropies[t]=-p.reduce((a,b)=>b>0?a+b*Math.log(b):a,0)/Math.log(7);
  }
  let state=previous.indexOf(Math.max(...previous));
  for(let k=positions.length-1;k>=0;k--){
    const t=positions[k];
    path[t]=state;
    state=back[t*7+state];
    if(path[t]===0) margins[t]=entropies[t]=NaN;
  }
  return { labelIds:path, labels:path.map(x=>labels[x]), margins, entropies };
}

// Accept an unmodified Ort logits tensor from a padded batch and the real-length
// input rows used to produce it. Feed each result to LCA decodeOffsetSpans.
export function batchS1(
  logits: {data:Float32Array, dims:readonly number[]},
  batch: {inputIds:number[],attentionMask:number[],tokenTypeIds:number[]}[],
  tau:number,
) {
  const [n,l,k]=logits.dims;
  if(logits.dims.length!==3 || n!==batch.length || k!==7 || n*l*k!==logits.data.length)
    throw Error("wrong output tensor");
  return batch.map((b,i)=>{
    if(b.inputIds.length>l || b.tokenTypeIds.length!==b.inputIds.length ||
       b.tokenTypeIds.some(v=>v!==0)) throw Error("single segment only");
    return decodeS1(logits.data.subarray(i*l*k,(i*l+b.inputIds.length)*k),b.inputIds,b.attentionMask,tau);
  });
}

if(import.meta.main){
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})){
    const {id,ids,z,tau}=JSON.parse(line);
    const result=decodeS1(z.flat(),ids,ids.map(()=>1),tau);
    process.stdout.write(JSON.stringify({id,labels:result.labelIds})+"\n");
  }
}
