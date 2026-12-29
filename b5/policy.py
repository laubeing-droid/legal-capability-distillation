"""Score only enabled actions. Integer scores are data, typed domains are human design."""
from pocket import choose
from run import J

LEX = J('lexicon.json')
M = LEX['methods']
S = J('scores.json')
TABLES = {'compiled':J('small_cross.json'), 'input':J('small.json')}

def value(mode,q,a):
    if mode == 'chars':
        return 1_000_000 * len(set(q)&set(a)) // max(1,len(set(q)|set(a)))
    if mode == 'order':
        return 0
    return S[mode][q][a]

def plan(mode, goals, options):
    if mode in TABLES and set(goals)<=set(TABLES[mode]['q']) and set(options)<=set(TABLES[mode]['a']):
        d=choose(goals,options,TABLES[mode])
        if d['status']=='certified_choice':
            return dict(d, table='pocket')
    t=dict(q=goals,a=options,stride=1,offset=[0]*len(goals),epsilon=[0]*len(goals),
           codes=[[value(mode,q,a) for a in options] for q in goals])
    d=choose(goals,options,t)
    return dict(d,table=mode)

def rank(mode, gap, names):
    # Same tie policy for non-certified controls. No privileged semantic ordering.
    pairs=[(value(mode,gap,M.get(n,n)),n) for n in names]
    return sorted(pairs, key=lambda p:(-p[0],p[1]))

# Regression diagnostics only. No task id, document, expected article or price.
DIAGNOSTICS={
    'swap_to_input':'compiled','swap_to_cross':'input',
    'chars_tiebreak':'chars','chars_progress':'chars',
    'legal':'legal','base':'base'
}

def intervention(mode,key,gap,names):
    normal=rank(key,gap,names)
    if gap=='引用未找到' and set(names)=={'verify','hold'}:
        if mode=='swap_to_input':
            return rank('input',gap,names)
        if mode=='swap_to_cross':
            return rank('compiled',gap,names)
    if mode.startswith('chars_') and len(normal)>1 and normal[0][0]==normal[1][0]:
        if mode=='chars_progress':
            return sorted(normal,key=lambda p:(-p[0],p[1]=='hold',p[1]))
        if mode=='chars_tiebreak':
            return sorted(normal,key=lambda p:(-p[0],-value('compiled',gap,M.get(p[1],p[1])),p[1]))
    return normal
