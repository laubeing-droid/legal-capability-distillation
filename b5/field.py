"""Replacement for B4 field.work. Receipts drive transitions, no verdict imports."""
from pathlib import Path
import json, re, resource, subprocess, time, io, zipfile
from hashlib import sha1
from docx import Document
from docx.shared import Pt
from docx.oxml.ns import qn

from field_legacy import filter_numbers
from run import LABELS, J, F, H, dumps, sections, source, dates, amounts, statute
from policy import plan, intervention, DIAGNOSTICS, M
import register
from open_headings import BOUNDED
from money import estimate
from agenda import search, combine
from transitions import REVISED, recover_numbers, repair_dates, period

CODE = '中华人民共和国民法典'
PDF = Path('data/official/code.pdf')
PDF_SHA = 'ca57d778725a918472cc5f1a5b9b7f86ab8ed829401ace44388a14ea58d05e56'
MODES = ('compiled','input','stationary','chars','order','shift','fixed','no_repair',
         'no_projection','no_guard','no_verify','alternative','no_calculator','fee_fix','join_only','local_only','reverse_ready','no_search_retry','normalize_first','nearest','wording2','wording3')+REVISED+tuple(DIAGNOSTICS)+tuple(sorted(BOUNDED))+('scope_only','inside_only','scoped')
BUDGET = 18

def digest(x):
    return H(dumps(x).encode())

class Hold(Exception):
    pass

class Port:
    def __init__(self, out):
        self.proc = subprocess.Popen(['node','--permission','--allow-fs-read='+str(Path.cwd()),
                                     '--allow-fs-read='+str(out.resolve()),'ports.mjs'],
                                    stdin=-1,stdout=-1,text=True)
    def call(self, name, **args):
        self.proc.stdin.write(dumps(dict(op=name,p=args))+'\n')
        self.proc.stdin.flush()
        r=json.loads(self.proc.stdout.readline())
        if 'error' in r:
            raise Hold('port_error:'+r['error'][:120])
        return r['result']

    def close(self):
        self.proc.stdin.close()
        self.proc.wait()
        self.proc.stdout.close()
        if self.proc.returncode:
            raise RuntimeError('bridge failed')

class Trace:
    def __init__(self, job, mode, limit):
        self.mode=mode
        self.key=DIAGNOSTICS.get(mode,mode if mode in MODES[:6] else 'compiled')
        self.key={'bounded_chars':'chars','bounded_input':'input','bounded_base':'stationary'}.get(mode,self.key)
        self.left=limit
        self.events=[]
        self.used={}
        self.dead=set()
        self.gaps=list(job['need'])
        self.job=job
        self.menu=[]

    def invalidate(self, parent):
        self.dead.add(parent)
        for e in self.events:
            if any(x['event'] in self.dead for x in e['from']):
                self.dead.add(e['id'])

    def get(self, i):
        # Validate the entire reachable ancestry, including dependencies shared by branches.
        pending=[i]
        checked=set()
        while pending:
            j=pending.pop()
            if j in checked:
                continue
            if j in self.dead or not 0 <= j < len(self.events):
                raise Hold('stale_dependency')
            e=self.events[j]
            if digest(e['receipt'])!=e['sha']:
                self.invalidate(j)
                raise Hold('changed_receipt')
            checked.add(j)
            pending.extend(x['event'] for x in e['from'])
        return self.events[i]['receipt']

    def select(self, gap, names, exclusions=None):
        ordered=intervention(self.mode,self.key,gap,names)
        if not ordered:
            raise Hold('no_enabled_action')
        action=ordered[0][1]
        self.menu.append(dict(gap=gap,chosen=action,scores=ordered,
                              excluded=exclusions or {},others='lower_score_or_stable_tie'))
        if action=='hold':
            raise Hold('selected_review')
        return action

    def step(self, op, args, links, fn):
        parents=[]
        for i,src,target,via in links:
            x=self.get(i)
            for key in src:
                x=x[key]
            parents.append(dict(event=i,path=src,arg=target,via=via,sha=digest(x)))
        h=digest([op,args])
        previous=self.used.get(h)
        if previous is not None:
            # An explicitly revoked proof and a new live parent are both required.
            # Do not reuse revoked data or retry writes. Each recheck consumes budget.
            live={x['event'] for x in parents}
            if (op not in {'references','ordinal','pdf','verify'} or previous not in self.dead
                    or not live or max(live)<=previous or live & self.dead):
                raise Hold('unchanged_repeat')
        if not self.left:
            raise Hold('budget')
        self.used[h]=len(self.events)
        self.left-=1
        t=time.monotonic_ns()
        try:
            v=fn()
        except (Hold,ValueError,OSError,KeyError,IndexError) as ex:
            v={'error':str(ex)[:140]}
        e={'id':len(self.events),'op':op,'args':args,'args_sha':h,'from':parents,
           'receipt':v,'sha':digest(v),'ns':time.monotonic_ns()-t,'remaining':self.left,
           'gaps':self.gaps.copy(),'menu':self.menu}
        self.menu=[]
        if previous is not None:
            e['revalidates']=previous
        self.events.append(e)
        if isinstance(v,dict) and 'error' in v:
            raise Hold('failed_'+op)
        return e['id']

def read_record(row, kind):
    url=row['url']
    if kind in ('law','review','period','joint','inventory'):
        p=Path('data/statutes')/(H(url.encode())[:16]+'.txt')
        raw=p.read_bytes()
        if sha1(b'blob %d\0'%len(raw)+raw).hexdigest()!=row['git_blob']:
            raise Hold('source_mismatch')
        text=raw.decode('utf-8-sig')
        heads={}
        current=None
        if kind=='inventory':
            text=text.replace('\r\n','\n')
            heads=register.sections(text,row,Hold)
            return dict(text=text,headings=heads,source_sha=F(p),url=url,official=row['official'])
        if kind=='review':
            for line in text.splitlines():
                label=line.strip('>*_` \t#*【】[]：:。　')
                if label in LABELS:
                    current=label
                    heads.setdefault(current,[])
                elif current and line.strip():
                    heads[current].append(line)
            heads={k:'\n'.join(v).strip() for k,v in heads.items() if v}
    else:
        p=source(url)
        text,heads=sections(p)
        if F(p)!=row['sha256']:
            raise Hold('source_mismatch')
    return dict(text=text,headings=heads,source_sha=F(p),url=url)

def find_source(t,b,idx):
    excluded={}
    for _ in range(3):
        initial='按案名查找' if t.job['kind']=='period' else '标题相似案例检索'
        op=t.select('重新检索' if excluded else initial,
                    [x for x in ('vector','overlap','bm25') if x not in excluded],excluded.copy())
        query=t.job['title']
        i=t.step(op,{'query':query},[],lambda:b.call(op,query=query))
        z=t.get(i)
        if len(z)>1 and z[0]['title']==query and z[0]['score']>z[1]['score']:
            url=z[0]['url']
            if len([r for r in idx if r['title']==query])!=1:
                raise Hold('ambiguous_title')
            row=next(r for r in idx if r['url']==url)
            return t.step('read',{'url':url},[(i,[0,'url'],'url','unique exact top')],
                          lambda:read_record(row,t.job['kind']))
        excluded[op]='not_unique_exact'
        if t.mode=='fixed':
            break
    raise Hold('search_failed')

def routes(t, doc, b):
    # Re-solve the remaining injection after each receipt, except in the frozen control.
    body=t.get(doc)
    text=body['text']
    available=list(body['headings']) + [M[x] for x in ('scan','references','money','date','execution')]
    opts=sorted(available,key=lambda s:H((t.job['title']+s).encode()))
    out={}
    frozen=[]
    while t.gaps:
        if not frozen:
            d=plan(t.key,t.gaps,opts)
            if not d.get('plans'):
                raise Hold('outside_contract')
            pairs=sorted(d['plans'][0]['pairs'], key=lambda x:(-x['weight'],x['need']))
            t.menu.append(dict(options=opts.copy(),allocation=d,others='lower_assignment_or_tie'))
            if t.mode=='fixed':
                frozen=pairs[1:]
            item=pairs[0]
        else:
            item=frozen.pop(0)
            t.menu.append(dict(frozen=item))
        name=item['action']
        op=next((x for x in ('scan','references','money','date','execution') if M[x]==name),'quote')
        if op=='quote':
            i=t.step('quote',dict(source_sha=body['source_sha'],heading=name),
                     [(doc,['headings',name],'text','select heading by integer allocation')],
                     lambda:body['headings'][name])
        elif op in ('scan','references','money'):
            i=t.step(op,dict(text=text),[(doc,['text'],'text','identity')],
                     lambda:amounts(text) if op=='money' else b.call(op,text=text))
        else:
            raise Hold('unbound_calculation')
        out[item['need']]=(i,name,op)
        opts.remove(name)
        t.gaps.remove(item['need'])
    return out

def explicit(text,rec,kind):
    hits=[]
    encoded=text.encode('utf-16-le')
    for group in ('references','unsupportedFormats'):
        for j,r in enumerate(rec[group]):
            pos=len(encoded[:2*r['anchor']['start']].decode('utf-16-le'))
            if not text.startswith(r['raw'],pos):
                raise Hold('anchor_mismatch')
            if group=='references':
                if r['subArticle'] or r['lawName'] not in ([CODE,'民法典'] if kind=='law' else [CODE]):
                    continue
                hits.append((pos,group,j,r['raw']))
            elif kind=='law' and '之' not in r['raw']:
                m=re.search(r'(?:中华人民共和国)?民法典[ \t　]*$',text[max(0,pos-24):pos])
                if m:
                    hits.append((pos-len(m[0]),group,j,m[0]+r['raw']))
    if not hits:
        raise Hold('no_explicit_reference')
    return min(hits)

def reference(t,b,di,ri,pages):
    text=t.get(di)['text']
    pos,group,j,raw=explicit(text,t.get(ri),'law' if t.job['kind']=='joint' else t.job['kind'])
    src=[group,j]
    row=t.get(ri)[group][j]
    if group=='unsupportedFormats' or row['lawName']!=CODE:
        t.events[ri]['issue']='unsupported_or_alias'
        if t.mode in ('no_repair','no_projection','fixed'):
            raise Hold('projection_disabled')
        t.select('引用未找到',['references','hold'],{'verify':'no_supported_reference'})
        projected='《'+CODE+'》'+raw[raw.index('第'):]
        ri=t.step('references',{'text':projected},
                  [(ri,src,'text','anchored explicit alias → canonical title'),
                   (di,['text'],'text','match preceding title at UTF16 anchor')],
                  lambda:b.call('references',text=projected))
        rows=t.get(ri)['references']
        if len(rows)!=1 or rows[0]['lawName']!=CODE or rows[0]['subArticle']:
            raise Hold('repair_unverified')
        row=rows[0]
        src=['references',0]
    article=row['articleNo']
    n=t.step('ordinal',dict(articleNo=article),[(ri,src+['articleNo'],'articleNo','identity')],
             lambda:b.call('ordinal',articleNo=article))
    index=t.get(n)
    if type(index)!=int or index not in pages:
        raise Hold('missing_pdf_entry')
    pi=t.step('pdf',dict(index=index,pdf_sha=PDF_SHA),[(n,[],'index','positive ordinal')],
              lambda:pages[index])
    page=t.get(pi)
    if page['hash']!=PDF_SHA:
        raise Hold('wrong_pdf')
    if t.mode=='no_verify':
        raise Hold('verification_unavailable')
    parents=[(ri,src+['lawName'],'ref.lawName','identity'),
             (ri,src+['articleNo'],'ref.articleNo','identity'),(pi,[],'page','identity')]
    for attempt in range(2):
        if attempt:
            if t.mode in ('no_repair','fixed') or t.get(vi)['status']!='not_found':
                raise Hold('unverified')
            article=page['text'].split()[0]
            if article==row['articleNo']:
                raise Hold('no_distinct_repair')
            parents=[parents[0],parents[2],(vi,['status'],'retry','not_found only'),
                     (pi,['text'],'ref.articleNo','heading, reparse and require ordinal equality')]
        t.select('引用未找到' if attempt else '核查引用出处',['verify','hold'],
                 {'references':'source already parsed'})
        args=dict(ref=dict(lawName=row['lawName'],articleNo=article),page=page)
        vi=t.step('verify',args,parents,lambda:b.call('verify',**args))
        result=t.get(vi)
        if result.get('status')=='ok' and result['articles']==[page] and result['sourceRef']==PDF_SHA:
            line=text[text.rfind('\n',0,pos)+1:].split('\n',1)[0].strip()
            if raw not in line:
                raise Hold('multiline_reference')
            return vi,line,dict(raw=raw,index=index,page=page['page'],text=page['text'],pdf_sha=PDF_SHA)
        t.events[vi]['issue']=result['status']
    raise Hold('unverified')

def elapsed(t,b,qi):
    i=t.step('dates',dict(text=t.get(qi)),[(qi,[],'text','identity')],
             lambda:[x.isoformat() for x in dates(t.get(qi))])
    if len(t.get(i))<2:
        i=repair_dates(t,qi,i)
    vals=t.get(i)
    if len(vals)!=2:
        raise Hold('missing_dates')
    op=t.select('两个日期相隔多少天',['date','execution','notice'])
    if op!='date':
        raise Hold('wrong_calculator_signature')
    labels=['起始时间','结束时间']
    d=plan(t.key,['开始日期','截止日期'],labels)
    t.menu.append(dict(allocation=d,options=labels,others='lower_assignment_or_tie'))
    positions=[labels.index(p['action']) for p in d['plans'][0]['pairs']]
    args={k:vals[v] for k,v in zip(('start_date','end_date'),positions)}
    if args['start_date']>=args['end_date']:
        raise Hold('nonpositive_interval')
    cal=t.step(op,args,[(i,[v],k,'date role allocation') for k,v in zip(args,positions)],
               lambda:b.call(op,**args))
    if type(t.get(cal))!=int or t.get(cal)<0:
        raise Hold('invalid_duration')
    return cal,dict(**args,days=t.get(cal))

def write_doc(p, dest):
    d=Document()
    d.core_properties.author=''
    normal=d.styles['Normal']
    normal.font.name="宋体"
    normal.font.size=Pt(11)
    normal._element.get_or_add_rPr().rFonts.set(qn('w:eastAsia'),'宋体')
    title='公布与施行日期核对单' if 'anniversary' in p else ('引条定位核对单' if 'dockets' not in p else '案例资料核对单')
    if 'fee' in p:
        title='执行申请费条件试算单'
    if 'cite_line' in p:
        title='司法文件日期与民法典引条核对单'
    if 'points' in p:
        title='裁判要点与金额逐笔核对单'
    d.add_heading(title,0)
    d.add_paragraph(p['title'])
    d.add_paragraph('待律师复核，未签发。仅核对所附材料，不认定案件事实、法律效力、期间起算或适用结论。')
    if 'dockets' in p:
        d.add_heading('文中出现的诉讼案号候选',2)
        d.add_paragraph('、'.join(p['dockets']))
    if 'points' in p:
        d.add_heading(p['points_heading'],2)
        for line in p['points'].splitlines():
            d.add_paragraph(line)
    d.add_heading(p.get('heading','引文所在行'),2)
    for line in p['quote'].splitlines():
        d.add_paragraph(line)
    if 'items' in p:
        d.add_heading('金额核对',2)
        if 'role' in p:
            d.add_paragraph('核对项目为'+p['role']+'。以下试算仅演示指定数额，未核定任何款项应当申请执行。')
            d.add_paragraph(p['passage'])
            d.add_paragraph('原文可能同时记载不同审级、撤销或驳回的情形。此处仅按文字定位，不表示该项判决仍然有效。')
        d.add_paragraph('按材料原文保留各次出现的金额。重复、被撤销或未获支持的金额不得相加或据以主张权利。')
        for line in register.lines(p):
            d.add_paragraph(line)
    if 'fee' in p:
        f=p['fee']
        d.add_heading('条件与试算结果',2)
        d.add_paragraph(f"原文金额为“{f['raw']}”。假设以 {f['amount_yuan']}元作为唯一执行标的，按存档工具试算，执行申请费为 {f['total_yuan']}元。")
        d.add_paragraph('未核实履行情况、申请范围及适用版本。请律师另核实际执行标的和收费依据。')
    if 'result' in p:
        d.add_heading('施行记录' if 'anniversary' in p else '结果摘录',2)
        for line in p['result'].splitlines():
            d.add_paragraph(line)
    if 'cite_line' in p:
        d.add_heading('引文所在行',2)
        d.add_paragraph(p['cite_line'])
    if 'citation' in p:
        c=p['citation']
        d.add_heading('民法典条首定位',2)
        d.add_paragraph(f"原文写作“{c['raw']}”。所附民法典 PDF 第{c['page']}页的条首行如下。")
        d.add_paragraph(c['text'])
        d.add_paragraph('仅定位主条。款项、完整条文与当时适用版本须另核。')
        d.add_paragraph('PDF SHA256  '+c['pdf_sha'])
    if 'anniversary' in p:
        x=p['dates']
        d.add_heading('日历核对',2)
        d.add_paragraph(f"公布日 {x['start_date']} 至施行日 {x['end_date']} 相隔 {x['days']}天。")
        d.add_paragraph(f"按公历推算，公布一周年为 {p['anniversary']}。不作为办案期限。")
    elif 'dates' in p:
        x=p['dates']
        d.add_heading('文内日期间隔',2)
        d.add_paragraph(f"本栏先出现的两个不同完整日期按时间排序为 {x['start_date']} 和 {x['end_date']}，相隔 {x['days']}天。此数不代表诉讼期限。")
    d.add_heading('复核来源',2)
    d.add_paragraph('第三方转录，非官网。尚需对照官方发布文本。' if 'github.com' in p['url'] else '归档网页，未核现行版本。')
    if 'official' in p:
        d.add_paragraph('官网目录所列原件地址')
        d.add_paragraph(p['official'])
        d.add_paragraph('本次实际读取的转录版本')
    d.add_paragraph(p['url'])
    d.add_paragraph('来源 SHA256  '+p['source_sha'])
    buffer=io.BytesIO()
    d.save(buffer)
    with zipfile.ZipFile(buffer) as src, zipfile.ZipFile(dest,'x') as destzip:
        for n in sorted(src.namelist()):
            destzip.writestr(zipfile.ZipInfo(n),src.read(n),compress_type=zipfile.ZIP_DEFLATED)
    return dict(path=str(dest),sha256=F(dest),bytes=dest.stat().st_size)

def execute(t,b,idx,pages,root):
    job=t.job
    kind=job['kind']
    if job.get('operation','draft')!='draft' or not job['title'].strip():
        raise Hold('permission_or_input')
    title=job['title']
    if kind=='joint':
        di,title,hit=search(t,b,idx,read_record,Hold)
    else:
        di=find_source(t,b,idx)
    body=t.get(di)
    readings=routes(t,di,b) if kind not in ('period','joint','role','inventory') else {}
    def required(goal,op):
        if goal not in readings or readings[goal][2]!=op:
            raise Hold('missing_type_'+op)
        return readings[goal][0]
    p=dict(title=title,url=body['url'],source_sha=body['source_sha'],
           decision='unsigned_review_candidate')
    deps=[(di,['source_sha'],'source_sha','identity'),(di,['url'],'url','identity')]
    proof=[]
    if kind not in ('law','period','fee','joint','inventory','role'):
        goal='案情梗概' if kind=='date' else '裁判主旨'
        qi=required(goal,'quote')
        p.update(heading=readings[goal][1],quote=t.get(qi))
        deps.append((qi,[],'quote','identity'))
        si=required('提取文书案号','scan')
        nums=t.get(si)
        z=filter_numbers(nums) if t.mode!='no_guard' else [n for n in nums if n.startswith('(')]
        if not z:
            z,si=recover_numbers(t,b,di,si,body['text'],Hold)
            if not z:
                raise Hold('missing_docket')
        p['dockets']=z
        deps.append((si,[],'dockets','B4 filter' if t.mode!='no_guard' else 'year prefix'))
    if kind in ('role','inventory'):
        register.register(t,b,di,p,deps,proof,Hold)
    elif kind=='joint':
        deps.append((hit,[0,'title'],'title','identity'))
        combine(t,b,di,p,deps,proof,pages,reference,Hold)
    elif kind=='fee':
        qi=required('生效裁判结论','quote')
        p.update(heading=readings['生效裁判结论'][1],quote=t.get(qi))
        deps.append((qi,[],'quote','identity'))
        estimate(t,b,qi,p,deps,proof,Hold)
    elif kind=='review':
        ri=required('生效裁判结论','quote')
        p['result']=t.get(ri)
        p['result_heading']=readings['生效裁判结论'][1]
        deps.append((ri,[],'result','identity'))
        proof.append(p['result'])
    elif kind=='period':
        period(t,b,di,p,deps,proof,Hold)
    elif kind=='date':
        t.gaps=['两个日期相隔多少天']
        ci,p['dates']=elapsed(t,b,qi)
        deps.extend([(ci,[],'dates.days','identity'),(ci-1,[],'dates','bound ISO values')])
    elif kind in ('cite','law'):
        t.gaps=['核查引用出处']
        ri=required('法条引用清单','references')
        vi,line,p['citation']=reference(t,b,di,ri,pages)
        if kind=='law':
            p['quote']=line
            deps.append((di,['text'],'quote','physical line at verified anchor'))
        proof.append(p['citation']['raw'])
        deps.extend([(ri,[],'citation.raw','first explicit match'),
                     (vi,['articles',0],'citation','verified heading, ordinal, page and PDF hash')])
    else:
        raise Hold('outside_contract')
    proof.append(p['quote'])
    t.gaps=['制作可复核简报']
    args={'entries':[dict(value=x,quote=body['text']) for x in proof]}
    ck=t.step('check',args,[(di,['text'],'entries.quote','identity'),*deps],
              lambda:b.call('check',**args))
    if t.get(ck)['counts']['pass']!=len(proof):
        raise Hold('unsupported_quote')
    t.select('制作可复核简报',['brief','hold'])
    dest=root/'candidate.docx'
    draft=t.step('brief',p,[*deps,(ck,['counts'],'permission','all quotes verified')],
                 lambda:write_doc(p,dest))
    t.gaps=['核查引用出处']
    receipt=t.get(draft)
    if F(dest)!=receipt['sha256']:
        raise Hold('file_changed')
    rd=t.step('readback',receipt,[(draft,[],'path','verified local draft')],
              lambda:b.call('readback',path=receipt['path']))
    anchors=proof+[p['title'],p['url'],p['source_sha'],'未签发',*p.get('dockets',[])]
    if 'citation' in p:
        c=p['citation']
        anchors.extend([c['text'],c['pdf_sha'],f"第{c['page']}页"])
    if 'dates' in p:
        x=p['dates']
        anchors.extend([x['start_date'],x['end_date'],f"{x['days']}天"])
    if 'anniversary' in p:
        anchors.append(p['anniversary'])
    if 'items' in p:
        anchors.extend(register.lines(p))
        anchors.append(p.get('official') or p['role'])
    if 'fee' in p:
        anchors.extend([p['fee'][k]+'元' for k in ('amount_yuan','total_yuan')]+['假设','执行申请费'])
    args={'entries':[dict(value=v,quote=t.get(rd)) for v in anchors]}
    last=t.step('check',args,[(rd,[],'entries.quote','docxToText'),(draft,[],'entries.value','draft fields'),*deps],
                lambda:b.call('check',**args))
    if t.get(last)['counts']['pass']!=len(anchors):
        raise Hold('readback_mismatch')
    for i in range(len(t.events)):
        t.get(i)
    t.gaps=[]
    return p

def work(job,b,idx,pages,root,mode='compiled',budget=BUDGET):
    if mode not in MODES or not 0<=budget<=BUDGET:
        raise ValueError('mode/budget')
    root.mkdir(parents=True,exist_ok=False)
    start=time.monotonic_ns()
    cpu=time.process_time_ns()
    t=Trace(job,mode,budget)
    product=None
    try:
        product=execute(t,b,idx,pages,root)
        status='draft'
        (root/'product.json').write_text(dumps(product))
    except Hold as reason:
        status=str(reason)
    return dict(job=job,mode=mode,budget=budget,permissions=['local_read','unsigned_draft'],
                human_confirmed=False,status=status,events=t.events,invalid=sorted(t.dead),
                unexecuted=t.menu,remaining=t.gaps,product_sha=digest(product) if product else None,
                ns=time.monotonic_ns()-start,cpu_ns=time.process_time_ns()-cpu,
                rss_kib=resource.getrusage(0).ru_maxrss)
