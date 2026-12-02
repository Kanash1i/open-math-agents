"""Rebuild the local A181199 Lean modules and audit their public theorems."""

import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def project_environment(project):
    def lake_environment(*argv):
        return subprocess.check_output(
            ["lake", "env", *argv], cwd=project, text=True
        ).strip()

    prefix = Path(lake_environment("lean", "--print-prefix"))
    paths = lake_environment("printenv", "LEAN_PATH").split(os.pathsep)
    return prefix / "bin" / "lean", [str((project / path).resolve()) for path in paths if path]


def module_name(path):
    return ".".join(path.with_suffix("").parts)


def public_theorems(source):
    # Each proof module has a named namespace containing its public declarations.
    namespace = []
    names = []
    for line in source.splitlines():
        opening = re.fullmatch(r"namespace ([\w.]+)", line)
        if opening:
            namespace.append(opening[1])
        closing = re.fullmatch(r"end ([\w.]+)", line)
        if closing and namespace and closing[1] == namespace[-1]:
            namespace.pop()
        theorem = re.match(r"^(?:@\[[^\]]+\]\s+)?(?:protected\s+)?(?:theorem|lemma)\s+([\w'.]+)", line)
        if theorem:
            names.append(".".join([*namespace, theorem[1]]))
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Lake project with the pinned mathlib dependency")
    parser.add_argument("--target", help="check only the transitive dependencies of this Lean module")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    lean, base_paths = project_environment(args.project.resolve())
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    print(version, flush=True)
    sources = {module_name(p.relative_to(root)): p for p in root.rglob("*.lean")}
    source_text = {mod: p.read_text() for mod, p in sources.items()}
    dependencies = {
        mod: set(re.findall(r"^import\s+([\w.]+)", src, re.MULTILINE)).intersection(sources)
        for mod, src in source_text.items()
    }
    if args.target:
        if args.target not in sources:
            parser.error(f"no such source module: {args.target}")
        pending = [args.target]
        needed = set()
        while pending:
            module = pending.pop()
            if module not in needed:
                needed.add(module)
                pending.extend(dependencies[module])
        sources = {name: path for name, path in sources.items() if name in needed}
        dependencies = {name: deps for name, deps in dependencies.items() if name in needed}
    with tempfile.TemporaryDirectory(prefix="a181199-verify-") as temp:
        build = Path(temp)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([temp, *base_paths])
        for mod in TopologicalSorter(dependencies).static_order():
            rel = sources[mod].relative_to(root)
            dst = build / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(sources[mod], dst)
            print(f"Checking {mod}", flush=True)
            subprocess.run(
                [str(lean), "-j", "3", "-o", str(rel.with_suffix(".olean")), str(rel)],
                cwd=build, env=env, check=True,
            )
        modules = [mod for mod in sources if not mod.startswith("OMAStatements.")]
        names = [name for mod in modules for name in public_theorems(source_text[mod])]
        audit = build / "AxiomAudit.lean"
        audit.write_text("\n".join([*(f"import {mod}" for mod in modules), "",
                                     *(f"#print axioms {name}" for name in names), ""]))
        report = subprocess.check_output([str(lean), audit.name], cwd=build, env=env, text=True)
        print(report, end="")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        audited = set()
        for name, axiom_list in re.findall(
            r"^'([^\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report, re.MULTILINE
        ):
            if name in audited:
                raise SystemExit(f"Duplicate axiom report for {name}")
            audited.add(name)
            found = {item.strip() for item in axiom_list.split(",") if item.strip()}
            if found - allowed:
                raise SystemExit(f"Unexpected axioms for {name}: {sorted(found - allowed)}")
        if audited != set(names):
            raise SystemExit(f"Incomplete axiom audit: missing={sorted(set(names) - audited)} "
                             f"unexpected={sorted(audited - set(names))}")
        print(f"Checked {len(modules)} proof modules and {len(names)} public theorems.")


if __name__ == "__main__":
    main()
