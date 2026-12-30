// Independently verify IDs with the original LCA tokenizer before using its span projection.
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { isDeepStrictEqual } from "node:util";
import { decodeS1,labels } from "../ner/viterbi.ts";
const lca=resolve(process.env.LCA??"/workspace/ner-lab/lca");
function file(name:string,digest:string) {
  const path=resolve(lca,name);
  if(createHash("sha256").update(readFileSync(path)).digest("hex")!==digest) throw Error();
  return path;
}
const {BertWordPieceTokenizer}=await import(pathToFileURL(file("packages/engine/src/ner/tokenizer.ts",
  "dabd094ee2182a19a99640547810f7ad661d97cf3c825547e25a51e12a2aee8a")).href);
const {decodeOffsetSpans}=await import(pathToFileURL(file("packages/engine/src/ner/inference.ts",
  "c7e74ccacf15250be9b2a7c274ad6a0b2837755a8bf9e151a84cf808377ad6cd")).href);
const tok=new BertWordPieceTokenizer(file("models/ner-cn-v3/vocab.txt",
  "45bbac6b341c319adc98a532532882e91a9cefc0329aa57bac9ae761c27b291c"));
function classify(enc:any,frame:any) {
  const {ids,z,tau,teacher}=frame;

  if (!isDeepStrictEqual(enc.inputIds,ids) || z.length!==ids.length || !Number.isFinite(tau) || tau<=0)
    throw Error("alignment");
  const raw:number[]=[], margins:number[]=[], entropies:number[]=[];
  for (const r of z) {
    if(r.length!==7 || !r.every(Number.isFinite)) throw Error("logits");
    const top=Math.max(...r);
    raw.push(r.indexOf(top));
    const a=r.map((x:number)=>Math.exp((x-top)/tau));
    const sum=a.reduce((x:number,y:number)=>x+y,0);
    const p=a.map((x:number)=>x/sum).sort((x:number,y:number)=>y-x);
    margins.push(p[0]-p[1]);
    entropies.push(-p.reduce((s:number,x:number)=>x>0?s+x*Math.log(x):s,0)/Math.log(7));
  }
  const selected=teacher?raw:decodeS1(z.flat(),ids,enc.attentionMask,tau).labelIds;
  return {raw,selected,margins,entropies};
}
export function project(text:string,frame:any){
  const enc=tok.encode(text,512);
  const {raw,selected,margins,entropies}=classify(enc,frame);
  const map=(y:number[])=>decodeOffsetSpans(enc.tokens,y.map(i=>labels[i]),enc.pieceOffsets,{margins,entropies});
  const alt=map(raw);
  const diff:number[]=[];
  for(let i=1;i<raw.length-1;i++) if(raw[i]!==selected[i]) diff.push(i);
  const cp=(n:number)=>[...text.slice(0,n)].length;
  const spans=(xs:any[])=>xs.map(s=>({...s,start:cp(s.start),end:cp(s.end)}));
  return {entities:spans(map(selected)),original:spans(alt),diff,selected};
}
export {decodeOffsetSpans,tok};
export async function classifyBatch(session:any,batch:any[],pad:number) {
  if(pad!==0 || batch.length===0 || batch.some(b=>b.tokenTypeIds.some((k:number)=>k!==0)
     || b.attentionMask.some((k:number)=>k!==1))) throw Error();
  const {zs,ms}=await session.exchange(batch.map(b=>b.inputIds));
  const rows=batch.map((b,i)=>classify(b,{ids:b.inputIds,z:zs[i],teacher:session.teacher,tau:session.tau}));
  for(const r of rows) {
    for(let i=1;i<r.raw.length-1;i++) if(r.raw[i]!==r.selected[i]) session.diff++;
  }
  return {labels:rows.map(r=>r.selected.map(k=>labels[k])),margins:rows.map(r=>r.margins),
          entropies:rows.map(r=>r.entropies),runMs:ms};
}
