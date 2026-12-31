#!/usr/bin/env python3
"""Independent finite accounting for the public TrialCases instance.

Print the entire Markdown ledger. No source parser, model, network or Lean
output is used. Execute with python3 -IB check_paths.py.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from typing import NamedTuple, Optional

# ScopeCases.both / ObserveValue.exampleCase / TrialCases.taskCase.
WORLDS = ((False, False), (True, False), (False, True), (True, True))
IDS, KEYS = (1, 2), (0, 1)
LIMIT = 1
LO = {1: 300, 2: 60}
PULSES = (0, 1, 2)
EXPIRY, HORIZON = 3, 3
WRITE = {0, 1, 9}
FACTS = (10, 11)
GRANTS = (KEYS, (1,))  # first pulse only
# External sources are two rules of family 7, each with one active test.
# Internal monitor is one family-7 constant leaf, initial deadline 2.
OUTSIDE = ((7, 10), (7, 11))
INSIDE = ((7,),)
DATES = (2,)


def plans(depth):
    if not depth:
        return list(IDS)
    kids = plans(depth - 1)
    return list(IDS) + list(product(KEYS, kids, kids))


def logical(p, w):
    log = []
    while isinstance(p, tuple):
        k, yes, no = p
        log.append((k, w[k]))
        p = yes if w[k] else no
    return p, tuple(log)


def note(rules, before, writes, dates, time):
    # No revision. Old and new dependency occurrences concatenate, even
    # when both point to the same key. Visits count both old and new lists.
    after = {**before, **writes}
    changed = [k for deps in rules for k in deps + deps
               if before.get(k) != after.get(k)]
    postings = [idx for k in changed for _ in range(2)
                for idx, deps in enumerate(rules) if k in deps]
    pending = tuple(t for t in dates if t > time)
    fired = len(dates) - len(pending)
    checks = fired + int(bool(pending))
    work = len(changed) + 3 * len(changed) + len(postings) + len(set(postings)) + checks
    evidence = 1 + len(rules) + len(writes) + len(pending) + fired + len(pending)
    return after, pending, work, evidence


class Bill(NamedTuple):
    external_work: int
    external_records: int
    permits: int
    tickets: int
    post_checks: int
    pre_checks: int
    registry: int
    inner_work: int
    inner_records: int

    @property
    def amount(self):
        return sum(self)


def attempt(p, w, limited):
    facts, tokens = {}, []
    outer_work = outer_keep = permits = ticket_keep = reserve = pulses = 0
    issued = None
    for t in PULSES:
        grant = GRANTS[limited] if t == 0 else KEYS
        delta = {k: int(w[b]) for b, k in enumerate(FACTS)} if t == 0 else {}
        before = facts
        facts, _, jobs, records = note(OUTSIDE, before, delta, (), t)
        outer_work += jobs
        outer_keep += records
        permits += 1 + len(FACTS) + len(grant) + len(IDS)
        reserve += len(tokens)
        pulses += 1
        # All ticks are stay. Prior is empty. Thus intake and post agree
        # on these external leaves and there are no receipt identifiers.
        for k, bit in tokens:
            assert k in grant and t <= EXPIRY
            assert before[FACTS[k]] == facts[FACTS[k]] == int(bit)
        if isinstance(p, int):
            assert p in IDS and t <= EXPIRY
            issued = p
            break
        k, yes, no = p
        if k not in grant:
            break
        bit = facts[FACTS[k]] == 1
        # Ticket header, one active visit, zero deadlines, full three-node rule.
        ticket_keep += 1 + 1 + 0 + (1 + 1 + 1)
        tokens.append((k, bit))
        p = yes if bit else no
    inner_work = inner_keep = 0
    if issued is not None:
        # Every registered key has zero fee and latency, delivery has no
        # route charge. The internal rule reads no destination or fact.
        assert all(bit == w[k] for k, bit in tokens)
        writes = [*tokens, (9, issued)]
        assert len(writes) == pulses
        state, dates = {}, DATES
        for t, (k, val) in zip(PULSES, writes):
            assert k in WRITE and t <= HORIZON and t <= 4
            state, dates, jobs, records = note(INSIDE, state, {k: int(val)}, dates, t)
            inner_work += jobs
            inner_keep += records
    return issued, Bill(outer_work, outer_keep, permits, ticket_keep, reserve,
                        reserve, pulses, inner_work, inner_keep)


def mean(vals):
    return Fraction(sum(vals), len(WORLDS))


class Result(NamedTuple):
    idx: int
    paths: tuple
    authority: str
    price: tuple
    nominal: Fraction
    net: Fraction
    threshold: Optional[int]


def evaluate(idx, p, limited, bands):
    paths, auth, prices, proposed = [], [], [], []
    for w in WORLDS:
        action, log = logical(p, w)
        issued, bill = attempt(p, w, limited)
        paths.append((action, len(log)))
        prices.append(bill.amount)
        proposed.append((LO[issued] if issued is not None else 0) - bill.amount)
        if issued is None:
            assert limited and p[0] == 0
            auth.append('B')
            cls = 'B'
        else:
            assert issued == action
            auth.append('Y')
            cls = str(len(log))
        # Check that prices within a band really agree before grouping.
        assert bands.setdefault((limited, cls), bill) == bill
    truth = ''.join('Y' if a == 2 or all(w) else 'N'
                    for (a, _), w in zip(paths, WORLDS))
    risk = mean(2 * (a == 1) for a, _ in paths)
    legal = 'N' not in truth and risk <= LIMIT
    nominal = mean(LO[a] for a, _ in paths)
    threshold = max(prices) if legal and 'B' not in auth else None
    # Exact penalty identity on all successful scans, before the cap filter.
    if 'B' not in auth:
        assert mean(proposed) == nominal - mean(prices)
    return Result(idx, tuple(paths), truth + '/' + ('Y' if risk <= LIMIT else 'N') +
                  '/' + ''.join(auth), tuple(prices), nominal, mean(proposed), threshold)


def ids(xs):
    return ','.join(str(x.idx) for x in xs) or '—'


def eligible(rows, cap):
    return [r for r in rows if r.threshold is not None and r.threshold <= cap]


def leaders(rows):
    if not rows:
        return []
    top = max(r.net for r in rows)
    return [r for r in rows if r.net == top]


def intervals(rows):
    # cap is the sole varying inequality. This list includes all changes,
    # even a change of feasible set that leaves the winners unchanged.
    starts = sorted({0} | {r.threshold for r in rows if r.threshold is not None})
    for i, low in enumerate(starts):
        high = starts[i + 1] - 1 if i + 1 < len(starts) else None
        here = eligible(rows, low)
        if high is not None:
            assert eligible(rows, high) == here
        yield low, high, here, leaders(here)


def vector(values):
    return '/'.join(str(v) for v in values)


def threshold(row):
    return '×' if row.threshold is None else str(row.threshold)


def main():
    catalog = plans(2)
    assert len(catalog) == len(set(catalog))
    bands = {}
    result = [[evaluate(i, p, flag, bands) for i, p in enumerate(catalog, 1)]
              for flag in (False, True)]
    full, restricted = result
    primary = catalog.index((0, (1, 1, 2), 2))
    mirror = catalog.index((1, (0, 1, 2), 2))
    stop = catalog.index(2)
    longest = next(k for k, row in enumerate(full)
                   if row.threshold is not None and row.nominal == full[primary].nominal
                   and row.net < full[primary].net)
    assert (full[primary].nominal == full[mirror].nominal == restricted[primary].nominal
            and full[primary].net == full[mirror].net)
    assert full[primary].price != full[mirror].price
    assert restricted[primary].threshold is None and restricted[mirror].threshold is not None
    print('# TrialCases 四行、深度二的独立穷举')
    print()
    print('用 Python 3 标准库及精确有理数，独立转录本例给定的结构和输入。脚本不读取 Lean 输出，不引用预填的赢家、价格或净值。运行 `python3 -IB check_paths.py` 即输出本文。')
    print()
    print(f'枚举深度上限 0、1、2 分别有 {len(plans(0))}、{len(plans(1))}、{len(catalog)} 棵树。'
          f'两种权限共核 {sum(map(len, result))} 个计划条件、{sum(map(len, result)) * len(WORLDS)} 条行轨迹。'
          '保留重复提问、不可达分支和所有并列最优项。输入为合成数学试件。')
    print()
    print('## 两种首拍权限下的全部预算分界')
    print()
    print('A 首拍可读槽 0 和 1，R 首拍仅可读槽 1。两侧后续均开放 0 和 1。每行收费不超过同一个非负整数上限，不能用均价抵消单行超额。')
    print()
    print('|权限|上限区间|可行数|本段新增可行编号|全部赢家编号|最优净值|')
    print('|---|---|---:|---|---|---:|')
    for label, rows in zip('AR', result):
        for low, high, here, best in intervals(rows):
            cap = f'{low}–{high}' if high is not None else f'≥{low}'
            new = [r for r in here if r.threshold == low]
            # Directly rescan every integer through one past the largest
            # row bill; beyond that the comparison cannot change.
            last = max(max(r.price) for r in rows) + 1 if high is None else high
            for fixed in range(low, last + 1):
                brute = [r for r in rows if r.authority == 'YYYY/Y/YYYY'
                         and all(v <= fixed for v in r.price)]
                assert here == brute and best == leaders(brute)
            value = best[0].net if best else '—'
            print(f'|{label}|{cap}|{len(here)}|{ids(new)}|{ids(best)}|{value}|')
    print()
    print('上限仅参与逐行价格比较，通过其它条件的计划恰在其四行最大价处加入，之后始终保留。脚本逐个重核至最大行价再加一。最后一档由比较的单调性覆盖更大上限。')
    print()
    print('## 费用复算')
    print()
    print('按 `Watch19`、`SeriesWatch`、`PathCharge` 的定义，外侧两槽首拍从缺值变为二值，即使写入 0 也算变化。旧新依赖列拼接后有四个变化键出现，探测十二次，双侧列表访问八项，去重写两行。无换版、无铃。以后两拍不新增变化。内侧沿用 `ScopeCases.plain` 的单槽常值叶，时刻 2 的到期项在此前各拍既存于快照又存于队列。到时触发后，快照不再含该日期。')
    print()
    print('按 `PulseCost`、`SeriesChoice` 的定义，每个实际消费的脉冲记录头、事实许可、槽许可及命令表。每张新票留票头、一次读取和三个规则节点。每张旧票在每次后续脉冲分别预留摄入、消费后两道检查。登记表旧前缀为空，每个已消费帧计一个登记位。无工作段，查询费、尾延迟和路由费均为零。')
    print()
    print('|权限|实问数或阻断|外工作|外证据|许可|票|消费后|摄入|登记|内工作|内证据|行价|')
    print('|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for (flag, cls), b in sorted(bands.items()):
        print('|'+('R' if flag else 'A')+'|'+cls+'|'+'|'.join(map(str, b))+f'|{b.amount}|')
    print()
    print('B 表示首拍询问槽 0 时被阻断，只收已发生的外部工作和保留证据，没有新票、内侧提交和路线收入。R 的许可表比 A 少一个槽位，首帧记录少一个计量单位。')
    print()
    print('## 同一名义分的反例')
    print()
    print(f'直接终止 2 是编号 {stop+1}。A 四行收费 {vector(full[stop].price)}，净值 {full[stop].net}。'
          f'先问 0、真时再问 1 的编号 {primary+1} 与交换顺序的编号 {mirror+1} 名义分均为 {full[primary].nominal}。'
          f'在 A 中四行收费分别为 {vector(full[primary].price)} 与 {vector(full[mirror].price)}，同得 {full[primary].net}。'
          f'编号 {longest+1} 名义分相同，四行均问两次，净值降为 {full[longest].net}。')
    print()
    print(f'在 R 中，编号 {primary+1} 四行均被阻断，行价 {vector(restricted[primary].price)}，'
          f'诊断净值 {restricted[primary].net}，禁止参选。编号 {mirror+1} 四行收费 {vector(restricted[mirror].price)}，'
          f'最低预算 {threshold(restricted[mirror])}，净值 {restricted[mirror].net}。'
          '两项变化来自权限和记录口径，不能推广成缩减权限必然提高净值。')
    print()
    print('## 每棵树的四行核对索引')
    print()
    print('沿 `LawfulTree.plans` 从 1 编号。1、2 直接终止。深度二提问树的编号为 `3 + 100k + 10(y−1) + (n−1)`，'
          'k 为首问键，y、n 为真、假臂深度一编号。深度一同样用 1、2 直接终止，提问子树编号为 `3 + 4k + 2(y−1) + (n−1)`，此时 y、n 为动作编号。')
    print()
    print('四行依次是键值 00、10、01、11。动作列给名义计划的四个动作。准入列按四行真值、组风险、四行发单分别记 Y、N 或 B。'
          '行动 1 要求两位均真，行动 2 无前提。风险按每个行动 1 损害 2、其余 0 取四行平均并与 1 比较。'
          '定额时刻 0、1、2，时延为零，无版本替换或重复回执，首拍后事实不变，旧票在余下时刻均有效。命令键不被内侧规则读取。'
          '因此在本例中除首拍权限外，发单后的其它日记条件均通过。')
    print()
    print('表中每格的四个价分别对照上限，门槛 × 表示再加预算也不合格。名义分为一组四行的原收入均值，净值为发单收入减实际收费的均值。'
          '无资格行保留表内计算值供诊断，不参与择优。完全同表的编号合并显示，未合并原树。')
    print()
    print('|编号|动作|名义分|A 准入|A 四行价|A 净值|A 门槛|R 准入|R 四行价|R 净值|R 门槛|')
    print('|---|---|---:|---|---|---:|---|---|---|---:|---|')
    classes = defaultdict(list)
    for a, b in zip(full, restricted):
        assert a.idx == b.idx and a.nominal == b.nominal and a.paths == b.paths
        fields = [vector(act for act, _ in a.paths), str(a.nominal)]
        for r in (a, b):
            fields.extend((r.authority, vector(r.price), str(r.net), threshold(r)))
        classes[tuple(fields)].append(a)
    for cols, members in classes.items():
        print('|'+ids(members)+'|'+'|'.join(cols)+'|')
    assert sorted(r.idx for group in classes.values() for r in group) == list(range(1, len(catalog)+1))
    print()
    print(f'共 {len(classes)} 个显示组，覆盖 {len(catalog)} 个不同编号。'
          '结果只适用于上述固定四行、一次首拍权限改变及整数总价上限，不估计其它输入分布、真实算力或真实办案收益。')


if __name__ == '__main__':
    main()
