"""Build the editable papers sequentially with Tectonic, retaining only PDFs."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PDF = HERE.parent / "output" / "pdf"


def build(source: Path, cached: bool) -> None:
    target = PDF / source.with_suffix(".pdf").name
    with tempfile.TemporaryDirectory(prefix="TLCA-18-tex-", dir=PDF) as folder:
        args = ["tectonic", "--keep-logs", "--outdir", folder]
        if cached:
            args.append("--only-cached")
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797120000")
        result = subprocess.run([*args, source.name], cwd=HERE, env=env, timeout=120,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            raise SystemExit(result.stdout)
        log = (Path(folder) / source.with_suffix(".log").name).read_text()
        output = re.search(r"Output written on [^\n]+\(([1-9][0-9]*) pages?,", log)
        errors = [s for s in log.splitlines()
                  if re.search(r"Overfull |Missing character:|undefined (references|citations)"
                               r"|(?:Citation|Reference) .* undefined|multiply defined", s)]
        if not output or errors:
            raise SystemExit(f"{source.name}: check output and layout\n" + "\n".join(errors))
        pages = int(output[1])
        (Path(folder) / target.name).replace(target)
    print(f"{target.name}  {pages} pages", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true", help="only use cached Tectonic resources")
    parser.add_argument("papers", nargs="*", help="paper names without .tex, default all")
    options = parser.parse_args()
    sources = {p.stem: p for p in sorted(HERE.glob("*.tex"))}
    unknown = set(options.papers) - sources.keys()
    if unknown:
        parser.error(f"unknown papers: {sorted(unknown)}")
    PDF.mkdir(parents=True, exist_ok=True)
    for name in options.papers or sources:
        build(sources[name], options.cached)
