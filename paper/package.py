"""Write a standalone archive of all editable TLCA 18 manuscripts."""
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / "output" / "TLCA-18-sources.zip"
INSTRUCTIONS = """TLCA 18 manuscripts

Each paper is a complete article. The bibliography is in the source.
Keep paper/tlca18.sty next to the articles. No system fonts, local figures,
other repositories or Lean installation are required to build the papers.

From the directory containing this file, with Python 3.11+ and Tectonic
0.17.0 on PATH, run

    python3 paper/build_tex.py

Tectonic downloads required TeX packages on the first build. When they are
cached, use --cached for an offline build. To build one paper, append its
name without the extension, for example

    python3 paper/build_tex.py trees

The output goes to output/pdf/. The builder uses a fixed SOURCE_DATE_EPOCH.
Use the same engine and TeX resources to reproduce the published bytes.

Proofs, source notes, reviews and instructions for the separate Lean check
are at https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence
"""


def package():
    files = [HERE / "build_tex.py", *sorted(HERE.glob("*.sty")), *sorted(HERE.glob("*.tex"))]
    entries = {"README.txt": INSTRUCTIONS.encode()}
    entries.update({"paper/" + path.name: path.read_bytes() for path in files})
    ARCHIVE.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(ARCHIVE, "w") as archive:
        for name, data in entries.items():
            entry = ZipInfo(name, date_time=(2026, 12, 13, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED)
    print(f"{ARCHIVE.name}  {len(entries)} files")


if __name__ == "__main__":
    package()
