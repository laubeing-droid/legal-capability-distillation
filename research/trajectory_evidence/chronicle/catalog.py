"""Rebuild the public source-line inventory for the 92 new named statements."""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[1] / "trajectory_verification"
CASES = set("""
CurrentRead.dormant CurrentRead.stopped CurrentRead.expiry CurrentRead.changedRule
EventTrack.aba EventTrack.splitRejection
PathCharge.rejected PathCharge.chargedRetry PathCharge.unequal PathCharge.missing
ReceiptUse.replayAfterRestore TrialCases.sameGoal TrialCases.capacity
""".split())


def main():
    names = re.findall(r"^'([^']+)'", (HERE / 'additional-axioms.txt').read_text(), re.M)
    assert len(names) == len(set(names)) == 92 and CASES <= set(names)
    print("# 新增声明逐项索引\n")
    print("按合并内核输出顺序列出。链接指向本批源码内的完整声明和前提。")
    print(f"{len(names)-len(CASES)} 项有参数或覆盖输入族，另有 {len(CASES)} 项固定算例或反例。")
    print("计数单位是有名称并列入公理核验的定理。辅助定义、私有引理和另行重放的审查片段不占此表。\n")
    print("| 总序 | 声明及起始行 | 性质 |")
    print("|---:|---|---|")
    for index, name in enumerate(names, 2096):
        mod, short = name.split('.')
        stage = 'chronicle'
        lines = (SRC / stage / (mod + '.lean')).read_text().splitlines()
        start, = [i for i, line in enumerate(lines, 1)
                  if line.startswith('theorem ') and line.split()[1] == short]
        kind = '固定输入' if name in CASES else '参数命题'
        print(f'| {index} | [`{name}`](../../trajectory_verification/{stage}/{mod}.lean#L{start}) | {kind} |')


if __name__ == "__main__":
    main()
