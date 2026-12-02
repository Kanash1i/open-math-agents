"""Create a reproducible source archive for a selected A181199 theorem module."""

import argparse
import gzip
import hashlib
import io
from pathlib import Path
import re
import tarfile

ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^import\s+([\w.]+)", re.MULTILINE)


def dependency_files(root, target):
    sources = {".".join(path.relative_to(root).with_suffix("").parts): path
               for path in root.rglob("*.lean")}
    pending = [target]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        path = sources[name]
        for dep in IMPORT.findall(path.read_text()):
            if dep in sources:
                pending.append(dep)
            elif dep != "Mathlib" and not dep.startswith(("Mathlib.", "Lean.", "Std.")):
                raise ValueError(f"{name} imports missing module {dep}")
    return sorted(sources[name].relative_to(root) for name in seen)


def build_archive(root, target, destination):
    sources = dependency_files(root, target)
    assets = [p for p in [Path("verify.py"), Path("README.md"), Path("certificate-notes.md"),
                           Path("bundle.py"), Path("LICENSE"), Path("NOTICE"), Path("make_class_table.py"),
                           Path("final-axioms.txt"), Path("verification.txt")] if (root / p).is_file()]
    entries = {str(p): (root / p).read_bytes() for p in sources + assets}
    sums = "".join(f"{hashlib.sha256(value).hexdigest()}  {name}\n"
                   for name, value in sorted(entries.items()))
    entries["SHA256SUMS"] = sums.encode()
    with destination.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", filename="", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as archive:
            for name, data in sorted(entries.items()):
                info = tarfile.TarInfo(f"A181199/{name}")
                info.mode = 0o644
                info.size = len(data)
                archive.addfile(info, io.BytesIO(data))
    print(f"{target}: {len(sources)} Lean modules, {sum((root / p).stat().st_size for p in sources):,} source bytes")
    print(f"{destination}: {destination.stat().st_size:,} archive bytes; SHA-256 {hashlib.sha256(destination.read_bytes()).hexdigest()}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", help="root module, e.g. ClassificationTableFive")
    parser.add_argument("destination", type=Path, help="output .tar.gz path")
    args = parser.parse_args()
    build_archive(ROOT, args.target, args.destination)


if __name__ == "__main__":
    main()
