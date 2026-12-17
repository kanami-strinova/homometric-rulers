"""Run from any directory with an unoptimised Python and NumPy."""
import os
from pathlib import Path
import subprocess
import sys

if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
               OMP_NUM_THREADS="1", PYTHONIOENCODING="utf-8", PYTHONOPTIMIZE="0")
    print("Finite checks of formulas, algorithms and examples. No minimax risks simulated.")
    for name in ("checks", "check_geometry", "check_revision", "select_lags",
                 "weighted", "continuous", "dual_grid", "check_hybrid", "comb_check"):
        print("\n==", name, "==", flush=True)
        subprocess.run([sys.executable, "-B", name+".py"], check=True, cwd=root, env=env)
    print("\nAll checks completed.")
