"""Run the thirteen reproducible checks and compare their printed records."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TESTS = [
    ("check_fisher.py", "check_fisher_results.txt"),
    ("check_linear.py", "check_linear_results.txt"),
    ("check_ends.py", "ends_results.txt"),
    ("design_dual.py", "design_dual_results.txt"),
    ("check_blocks.py", "blocks_results.txt"),
    ("obstruction_low.py", "obstruction_low_results.txt"),
    ("obstruction_check.py", "obstruction_results.txt"),
    ("edge_check.py", "edge_results.txt"),
    ("balanced_verify.py", "balanced_results.txt"),
    ("alt_check.py", "alt_results.txt"),
    ("rare_verify.py", "rare_results.txt"),
    ("gap_blocks.py", "gap_blocks_results.txt"),
    ("gap_rank.py", "gap_rank_results.txt"),
]


def main():
    for script, log in TESTS:
        print(f"Checking {script}",flush=True)
        output = subprocess.check_output(
            [sys.executable, "-X", "utf8", str(ROOT/script)], cwd=ROOT,
            text=True, encoding="utf-8")
        expected = (ROOT/log).read_text(encoding="utf-8-sig")
        if output.strip() != expected.strip():
            raise AssertionError(f"{script} differs from {log}\n{output}")
    print("All thirteen computations matched their reference records.")


if __name__ == "__main__":
    main()
