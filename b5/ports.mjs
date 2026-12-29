// Local bridge names are research aliases. All leaf functions are pinned Juscite code.
import * as rank from './data/legal/lib/case-research-scoring.js'
import {extractCaseNumbers} from './data/legal/case-source-guard.js'
import {extractLawReferences} from './data/legal/verify/lawReferenceExtractor.shared.js'
import {chineseArticleNoToIndex} from './data/legal/lib/article-parsers.js'
import {parseYuanToCents,centsToYuanString} from './data/legal/calc/arithmetic.js'
import {calculatePure} from './data/legal/calc/calculators.js'
import {daysBetween} from './data/legal/calc/upstream/exec-finance-ref/interest-calc.js'
import {verifyCitation} from './data/legal/citation-verify.js'
import {docxToText} from './data/workspace/materials-lib/extract-ooxml.mjs'
import {verifyQuoteBack} from './data/flow/quote-back.mjs'
import fs from 'node:fs'
import readline from 'node:readline'
const idx = JSON.parse(fs.readFileSync('index.json'))
const rankers = {
  vector:rank.charVectorSimilarityScore,
  overlap:rank.tokenOverlapScore,
  bm25:(queryText,documentText)=>rank.bm25ProxyScore({queryText,documentText})
}
const pdfHash='ca57d778725a918472cc5f1a5b9b7f86ab8ed829401ace44388a14ea58d05e56'
const routes = {
  passages: p=>rank.selectRelevantPassages(p),
  currency: p=>p.values.map(raw=>{
    try {
      const cents=parseYuanToCents(raw,'人民币')
      return {accepted:true,cents:String(cents),yuan:centsToYuanString(cents)}
    } catch(e) {
      return {accepted:false,reason:e.message}
    }
  }),
  scan: p=>[...extractCaseNumbers(p.text)],
  references: p=>extractLawReferences(p.text),
  ordinal: p=>chineseArticleNoToIndex(p.articleNo),
  execution: p=>calculatePure('court_fee.execution',p),
  difference: p=>calculatePure('date.difference',p),
  date: p=>daysBetween(p.start_date,p.end_date),
  verify: p=>verifyCitation(p.ref,{lookup:async ref=>{
    // The injected port only attests a literal heading in the fixed PDF.
    const a=p.page
    if (!a || a.hash!==pdfHash || ref.lawName!=='中华人民共和国民法典' ||
        chineseArticleNoToIndex(ref.articleNo)!==a.index ||
        a.text.split(/\s/)[0]!==ref.articleNo)
      return {status:'not_found',reason:'no_exact_pdf_heading'}
    return {status:'ok',document:{title:ref.lawName},articles:[a],
            sourceRef:a.hash,gate:'text_location_only'}
  }}),
  readback:p=>docxToText(fs.readFileSync(p.path)),
  check:p=>verifyQuoteBack(p.entries)
}
for await(const line of readline.createInterface({input:process.stdin})){
  try{
    const {op,p}=JSON.parse(line)
    const result=Object.hasOwn(rankers,op)?
      idx.map(({title,url})=>({title,url,score:rankers[op](p.query,title)}))
         .sort((a,b)=>b.score-a.score).slice(0,4):await routes[op](p)
    console.log(JSON.stringify({result}))
  }catch(e){console.log(JSON.stringify({error:String(e)}))}
}
