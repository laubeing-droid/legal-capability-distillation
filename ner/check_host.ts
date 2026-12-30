// S1 read-only adapter test. Stored dev emissions plus one synthetic decoder counterexample.
// Do not log token IDs, text, decoded locations, or exception payloads.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { isDeepStrictEqual as eq } from "node:util";

const digest = (data: string | Uint8Array) => createHash("sha256").update(data).digest("hex");
function requireCheck(ok: boolean) {
  if (!ok) throw Error();
}
function checked(file: string, pin: string) {
  const data = readFileSync(file);
  requireCheck(digest(data) === pin);
  return data.toString("utf8");
}

let stage = "source-integrity";
try {
  const root = resolve(process.env.LCA ?? "/workspace/ner-lab/lca");
  const upstream = resolve(root, "packages/engine/src/ner");
  const model = resolve(root, "models/ner-cn-v3");
  const here = import.meta.dirname;
  const probe = JSON.parse(checked(resolve(here, "results/probe.json"),
    "9ede897a897d5f8ff0ba02c62c9bc4aabd481ac6269e5f44da911750a05d571e"));
  requireCheck(probe.probe_only === true && probe.commit === "d00f7a3f72add414946a770724993a7ca4ad2f58");
  checked(resolve(here, "viterbi.ts"), "88951c02d798434cb0c6f4c450215fb1aa3188c8d5609e8c8c0a2bcc5c188872");
  checked(resolve(upstream, "tokenizer.ts"), "dabd094ee2182a19a99640547810f7ad661d97cf3c825547e25a51e12a2aee8a");
  checked(resolve(upstream, "inference.ts"), "c7e74ccacf15250be9b2a7c274ad6a0b2837755a8bf9e151a84cf808377ad6cd");
  checked(resolve(model, "manifest.json"), probe.manifest);
  const config = JSON.parse(checked(resolve(model, "config.json"), probe.files["config.json"].sha256));
  const path = resolve(model, "vocab.txt");
  const vocab = checked(path, probe.files["vocab.txt"].sha256).split("\n").map(t => t.replace(/\r$/, ""));
  const { batchS1, decodeS1, labels } = await import("./viterbi.ts");
  const { BertWordPieceTokenizer } = await import(pathToFileURL(resolve(upstream,"tokenizer.ts")).href);
  const { decodeOffsetSpans } = await import(pathToFileURL(resolve(upstream,"inference.ts")).href);
  const tokenizer = new BertWordPieceTokenizer(path);
  requireCheck(labels.every((label,i) => config.id2label[i] === label));

  stage = "probe";
  const ids: number[] = probe.synthetic_ids;
  const rows: number[][] = probe.logits;
  const n = ids.length;
  const source = ids.slice(1,-1).map(i => vocab[i]).join("");
  // Digest of the original 28-character literal in teacher.py:probe.
  requireCheck(digest(source) === "ffe6aa45530f8fc58d1935244c822b38425e9d9ad0ea723b7493db2678d630bd");
  requireCheck(n === source.length + 2 && rows.length === n && rows.every(row =>
    row.length === 7 && row.every(x => Number.isFinite(x) && Math.fround(x) === x)));
  const raw = rows.map(row => labels[row.indexOf(Math.max(...row))]);
  requireCheck(eq(raw,probe.predicted));
  const encode = (text: string) => tokenizer.encode(text, config.max_position_embeddings);
  const original = encode(source);
  requireCheck(eq(original.inputIds, ids));
  const data = Float32Array.from(rows.flat());
  const one = {data, dims:[1,n,7]};
  const result = batchS1(one,[original],1)[0];
  const project = (enc: typeof original, row: typeof result) =>
    decodeOffsetSpans(enc.tokens,row.labels,enc.pieceOffsets,
      { margins:row.margins, entropies:row.entropies });
  const spans = project(original,result);
  requireCheck(eq(result.labels,raw) && spans.length === 3);

  stage = "offsets";
  // Same WordPiece IDs, altered positions only. No new teacher call.
  const gap = " \r\n\t";
  const spaced = encode(source.split("").join(gap));
  requireCheck(eq(spaced.inputIds,ids));
  const spread = project(spaced,result);
  requireCheck(spread.length === spans.length);
  let across = 0;
  for (let i=0; i<spans.length; i++) {
    const a = spans[i], b = spread[i];
    const stride = gap.length + 1;
    requireCheck(a.end > a.start && b.start === a.start*stride &&
      b.end === (a.end-1)*stride+1 && b.label === a.label && !b.reviewRequired &&
      Number.isFinite(a.score) && Number.isFinite(a.entropy) &&
      b.score === a.score && b.entropy === a.entropy);
    if (b.end - b.start > a.end - a.start) across++;
  }
  requireCheck(across === 3);

  stage = "batch-and-orphans";
  // Structural checks only. Slice real emissions starting at the first I of
  // each class, keeping CLS and SEP. Tail slots are ignored padding.
  const starts = [2,4,6].map(i => raw.indexOf(labels[i]));
  requireCheck(starts.every(i => i>1 && i<n-1));
  const batch = [original, spaced, encode(gap), ...starts.map(i => encode(source.slice(i-1)))];
  const packed = new Float32Array(batch.length*n*7);
  packed.set(data);
  packed.set(data,n*7);
  for (const [j,i] of [n-1,...starts].entries()) {
    const enc = batch[j+2];
    requireCheck(eq(enc.inputIds,[ids[0],...ids.slice(i)]));
    packed.set(Float32Array.from([rows[0],...rows.slice(i)].flat()),(j+2)*n*7);
  }
  const decoded = batchS1({data:packed,dims:[batch.length,n,7]},batch,1);
  requireCheck(eq(decoded[0],result) && eq(decoded[1],result) && project(batch[2],decoded[2]).length===0);
  let nativeOrphans = 0;
  for (const [j,i] of starts.entries()) {
    const enc = batch[j+3];
    const plain = decodeOffsetSpans(enc.tokens,[raw[0],...raw.slice(i)],enc.pieceOffsets);
    if (plain[0]?.reviewRequired === true) nativeOrphans++;
  }
  requireCheck(nativeOrphans === starts.length);
  let illegal = 0;
  for (const [i,row] of decoded.entries()) {
    const y = row.labelIds;
    requireCheck(y.length === batch[i].inputIds.length && y[0]===0 && y.at(-1)===0);
    for (let j=1; j<y.length-1; j++) {
      if ([2,4,6].includes(y[j]) && ![y[j],y[j]-1].includes(y[j-1])) illegal++;
    }
    for (const s of project(batch[i],row)) requireCheck(!s.reviewRequired);
  }
  requireCheck(illegal === 0);

  stage = "row-confidence-is-not-path-confidence";
  // The highest emission I-PER is illegal initially. Legal B-PER barely beats O.
  const logits = [1,1.001,12,-10,-10,-10,-10];
  const padding = Array(7).fill(0);
  const single = decodeS1([...padding,...logits,...padding],[101,ids[1],102],[1,1,1],1);
  const gapLegal = logits[1]-logits[0];
  requireCheck(labels[logits.indexOf(Math.max(...logits))] === "I-PER" &&
    single.labels[1] === "B-PER" && Math.abs(gapLegal-.001)<1e-12 &&
    Math.abs(single.margins[1]-.99995)<1e-6 && Math.abs(single.entropies[1]-.000206)<1e-6);

  stage = "rejection";
  const bad = [
    () => batchS1({data,dims:[n,7]},[original],1),
    () => batchS1({data,dims:[1,n,6]},[original],1),
    () => batchS1({data:data.subarray(0,-1),dims:[1,n,7]},[original],1),
    () => batchS1(one,[original,spaced],1),
    () => batchS1(one,[{...original,attentionMask:original.attentionMask.slice(1)}],1),
    () => batchS1(one,[{...original,tokenTypeIds:original.tokenTypeIds.map(()=>1)}],1),
    () => batchS1(one,[original],0),
  ];
  let rejected = 0;
  for (const attempt of bad) {
    try { attempt(); } catch { rejected++; }
  }
  requireCheck(rejected === bad.length);
  console.log(JSON.stringify({node:process.version, probe:one.dims, argmaxAgreement:n,
    candidates:spans.length, acrossWhitespace:across, structuralBatch:[batch.length,n,7],
    blankCandidates:0, nativeCropReviews:nativeOrphans, illegalI:illegal, rejected,
    synthetic:{row:"I-PER",path:single.labels[1],gapLegal,margin:single.margins[1],entropy:single.entropies[1]}}));
} catch {
  console.error("S1 host contract failure at " + stage);
  process.exitCode = 1;
}
