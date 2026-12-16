"""Reproduce the two finite ruler checks in example-check.md, section 4.

Python 3.10+ with the standard library only. Run python example_checks.py
to write example_checks.txt beside this script, or add --check to compare
with the saved report without changing it.
"""

import argparse
from fractions import Fraction
from pathlib import Path
from random import Random


Q, B, T = 8000, 80, 64
D, DIM = 4 * Q, 6 * Q
START = DIM // 4
SEED = 3119
WINDOW = range(D - 32 * B, D + 32 * B + 1)
REPORT = Path(__file__).with_name("example_checks.txt")

# Offsets and published (base size, ruler size, smallest non-target window count).
CASES = (
    ((3, 19, 67), (6383, 19149, 24)),
    ((3, 19, 67, 243, 259, 275), (6474, 19422, 12)),
)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def make_base(targets, rng):
    """Implement the forced endpoints, four-grid and forbidden-difference graph."""
    forbidden = {1, 2, 3} | {e + j for e in targets for j in range(-3, 4)}
    shifts = forbidden | {-h for h in forbidden}

    def neighbors(x):
        return {x + h for h in shifts if 0 <= x + h <= DIM - 4}

    grid = (set(range(0, Q - 4 * B, 4))
            | set(range(2 * Q + 4 * B, 4 * Q - 4 * B, 4))
            | set(range(5 * Q + 4 * B, DIM, 4)))
    forced = (set(range(0, T, 4)) | set(range(DIM - T, DIM, 4))
              | {START} | {START + e - 3 for e in targets})
    require(forced - {START} <= grid, "forced points outside the grid")
    adjacent = {j for x in forced for j in neighbors(x)}
    baseline = forced | (grid - adjacent)
    require(grid - baseline == {START + e + 1 for e in targets},
            "unexpected grid exclusions")

    # Draw exactly once per eligible position, always in increasing order.
    eligible = [x for x in range(DIM - 3) if x not in forced and x not in adjacent]
    denominator = 20 * len(targets)
    marked = {x for x in eligible if rng.random() < 1 / denominator}
    base = forced | {x for x in baseline | marked if neighbors(x).isdisjoint(marked)}
    require(min(base) == 0 and max(base) == DIM - 4, "wrong base endpoints")
    for h in forbidden:
        origins = {x for x in base if x + h in base}
        expected = {START} if h + 3 in targets else set()
        require(origins == expected, f"base violates the prescribed pairs at {h}")
    return base, len(eligible), len(marked)


def counts(points):
    """Count all nonnegative lags exactly, with no circular wrap or FFT."""
    bits = bytearray((DIM + 7) // 8)
    for x in points:
        bits[x // 8] |= 1 << (x % 8)
    mask = int.from_bytes(bits, "little")
    return [(mask & (mask >> h)).bit_count() for h in range(DIM)]


def verify_case(offsets, expected, rng):
    targets = {D + b for b in offsets}
    require(all(e % 16 == 3 for e in targets), "incorrect offset class")
    base, draws, marked = make_base(targets, rng)
    a = {x + j for x in base for j in (0, 1, 3)}
    b = {x + j for x in base for j in (0, 2, 3)}
    require(len(a) == len(b) == 3 * len(base), "sum not direct")
    require(a != b and {DIM - 1 - x for x in a} != b, "trivial homometric pair")
    for points in (a, b):
        require(min(points) == 0 and max(points) == DIM - 1, "wrong endpoints")
        for e in targets:
            require({x for x in points if x + e in points} == {START},
                    f"incorrect unique pair at lag {e}")

    mr, ma, mb = counts(base), counts(a), counts(b)
    require(sum(ma[1:]) == len(a) * (len(a) - 1) // 2, "pair count mismatch")
    for h in range(DIM):
        conv = 3 * mr[h] + sum(mr[abs(h + j)] for j in (-3, -2, -1, 1, 2, 3)
                               if abs(h + j) < DIM)
        require(ma[h] == mb[h] == conv > 0, f"lag {h} fails the exact check")

    minimum = min(ma[h] for h in WINDOW if h not in targets)
    row = (len(base), len(a), minimum)
    require(row == expected, f"example-check.md gives {expected}, computed {row}")
    far_ratio = min(Fraction(ma[h], min(DIM - h, abs(h - D)))
                    for h in range(DIM) if h not in WINDOW)
    singletons = [h for h in range(DIM) if ma[h] == 1]
    return [
        f"偏移量 {list(offsets)}，抽样概率 1/{20 * len(targets)}",
        f"可标记位置 {draws}，实际标记 {marked}",
        f"基点数 {len(base)}，每尺点数 {len(a)}，窗口内其余滞后最小重数 {minimum}",
        f"全部重数为 1 的滞后 {singletons}",
        f"窗口外 m_h/min(d-h, |h-D|) 的最小值为 {far_ratio}",
        f"两尺在每个指定滞后 e 的唯一点对均为 ({START}, {START}+e)。",
        f"全部 {DIM} 个非负滞后均重数相等、为正且符合卷积公式。两尺不互为平移或镜像。",
    ]


def report_text():
    rng = Random(SEED)
    lines = [
        "example-check.md 第四节的有限几何核验",
        f"d={DIM}, q={Q}, D={D}, B={B}, t={T}, x_*={START}",
        f"Python random.Random({SEED})，两例连续使用同一个随机数流。",
        "按坐标升序对每个可标记位置调用一次 random()，以小于 1/(20|E|) 为入选条件。",
        f"滞后范围为 [0,{DIM-1}]，窗口为 [{WINDOW.start},{WINDOW.stop-1}]，均含两端。",
        "示例使用缩小的几何参数。抽样使用浮点阈值，固定点集后的重数与比值均用整数或分数精确计算。",
        "这些检查只验证两个有限构造，不检验高阶无关系条件、渐近重数常数或极小极大风险。",
    ]
    for offsets, expected in CASES:
        lines.append("")
        lines.extend(verify_case(offsets, expected, rng))
    lines.extend(["", "两组核验通过，四项表格数据均与第四节一致。"])
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify existing report only.")
    args = parser.parse_args()
    text = report_text()
    if args.check:
        if not REPORT.exists() or REPORT.read_text(encoding="utf-8") != text:
            raise SystemExit("Missing or stale example_checks.txt")
        print("PASS: both examples reproduce example_checks.txt")
    else:
        REPORT.write_text(text, encoding="utf-8", newline="\n")
        print("PASS: both examples verified, wrote example_checks.txt")


if __name__ == "__main__":
    main()
