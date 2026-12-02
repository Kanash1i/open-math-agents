"""Rebuild and audit the signed Pascal-row results in a fresh Lake environment."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("project", type=Path, help="Lake project with the pinned mathlib dependency")
project = parser.parse_args().project.resolve()
source = Path(__file__).resolve().parent
modules = ["upstream/Reference", "Exchange", "Pell", "PeriodSupport", "ExponentialZeros",
           "PeriodicSpectrum", "FibonacciSpectrum", "DifferenceSpectrum", "PeriodicCounts",
           "PeriodicExceptions", "SparseResidue", "SparseExceptions", "Realization", "Interpolation",
           "SharpPeriodicTest", "PhaseRecurrence", "FiveStep", "FiveSignsData", "TernaryFive", "SignedClassification"]
groups = {
    "PascalSavings": "save_one save_two pellRow_strict",
    "Fib743.PeriodSupport": "profile_unit correlation_le_support support_bound even_center odd_center five_dvd_period fixed_residue_counterexample",
    "Fib743.ExpZeros": "no_full_zeros card_zeros_lt card_power_zeros_lt",
    "A399743.Periodic": "complex_spectrum base_pos base_strictAnti periodic_spectrum fibonacci_phase excludes_fibonacci_bases golden_frequency_iff conjugate_frequency_iff difference_spectrum freqSet_card diffSet_eq_of_dvd diffSet_card_le residue_count agree_class_or_short block_mass sparse_eventually_misses sparse_residue_miss finite_test nonfive_card_bound sparse_card_bound cosineMode_formula weightedRow_realization realize_coefficients annihilating_coefficients exact_zero_set prescribe_phase_hits recurrence_zero recurrence_misses_after_first weightedRow_five_step five_step five_signs_data singletonFour_exception ternary_phase ternary_single_hit ternary_fifteen_tests late_hit_iff_one_each unique_even_odd_phases",
}
theorems = [ns + "." + n for ns, group in groups.items() for n in group.split()]
def lake(*command):
    return subprocess.check_output(["lake", "env", *command], cwd=project, text=True).strip()
lean = Path(lake("lean", "--print-prefix")) / "bin/lean"
deps = [str((project / path).resolve()) for path in lake("printenv", "LEAN_PATH").split(os.pathsep) if path]
with tempfile.TemporaryDirectory(prefix="pascal-row-proofs-") as folder:
    build = Path(folder)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, *deps]))
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    for module in modules:
        path = source / (module + ".lean")
        shutil.copyfile(path, build / path.name)
        print("Compiling", path.name, flush=True)
        subprocess.run([lean, "-j", "3", "-o", path.stem + ".olean", path.name], cwd=build, env=env, check=True)
    audit = build / "Audit.lean"
    audit.write_text("\n".join([*("import " + Path(m).name for m in modules), "",
                               *("#print axioms " + t for t in theorems), ""]))
    report = subprocess.check_output([lean, audit.name], cwd=build, env=env, text=True)
    print(report, end="")
    found = {}
    for name, ax in re.findall(r"^'([^\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report, re.MULTILINE):
        found[name] = {item.strip() for item in ax.split(",") if item.strip()}
    if set(found) != set(theorems):
        raise SystemExit(f"Incomplete audit: {sorted(set(theorems) ^ set(found))}")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, axioms in found.items():
        if not axioms <= allowed:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(axioms - allowed)}")
    print(f"Checked {len(modules)} modules and {len(found)} named results in a clean directory.")
