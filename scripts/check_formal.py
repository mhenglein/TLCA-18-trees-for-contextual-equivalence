"""Rebuild Peng at a fixed revision and replay the upstream and local proofs."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parents[1] / "verification"
URL = "https://github.com/Galuisss/first-visit-trees-lean.git"
PIN = "8f335ecae545302588613fbad64c0ca75cc20dc6"
VERSION = "leanprover/lean4:v4.36.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(report, expected):
    for name, deps in expected.items():
        prefix = re.escape(repr(name))
        matches = re.findall("^" + prefix + r" (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])$",
                             report, re.MULTILINE)
        if len(matches) != 1 or set(matches[0].split(", ") if matches[0] else []) != set(deps):
            raise ValueError(f"Missing, duplicate or changed axiom report for {name}")
        if not set(deps) <= ALLOWED:
            raise ValueError(f"Unexpected axiom for {name}")


def verify(root):
    def run(*args, **kw):
        return subprocess.run(args, cwd=root, check=True, **kw)

    def output(*args):
        return run(*args, stdout=subprocess.PIPE, text=True).stdout.strip()

    run("git", "init", "-q")
    run("git", "fetch", "-q", "--depth=1", URL, PIN)
    run("git", "checkout", "-q", "--detach", "FETCH_HEAD")
    if output("git", "rev-parse", "HEAD") != PIN:
        raise ValueError("Wrong upstream revision")
    for folder in (root, HERE):
        if (folder / "lean-toolchain").read_text().strip() != VERSION:
            raise ValueError("Toolchain pin changed")
    version = output("lake", "env", "lean", "--version")
    if not version.startswith("Lean (version 4.36.0,"):
        raise ValueError(version)
    print(PIN, version, flush=True)
    run("lake", "build", "--wfail")
    lean = ("lake", "env", "lean", "-DwarningAsError=true")
    report = output(*lean, "Audit.lean")
    roots = output(*lean, "ExportRoots.lean").splitlines()
    modules = ("Universal", "Simulation", "Finite", "Classification", "ConsequencesX", "Labels",
               "Recognition", "Complexity", "Upper", "Levels", "Diagonal", "Coding",
               "Sites", "Branches", "Hierarchy",
               "Obstructions", "Basis", "Representation",
               "Realizer", "DataFolds", "TermFolds", "SearchProgram", "UnboundedSearch", "Effective",
               "Numeric", "Arithmetic", "Course", "ListCodes", "TermCodes", "TreeRec",
               "BetaCodes", "DiagonalCodes", "FrameCodes", "Waves", "Bounds", "ClockCodes",
               "NormalForms", "IndexSets", "ApplicationTest", "Completeness", "Schemes",
               "Certificates", "SingleSearch", "IndexTheorem", "Kleene",
               "BerTree", "BerEvents", "BerLaws", "BerRun", "BerStream",
               "BerBound", "RealPR", "TopSync", "TopCodes", "TopResult",
               "BerHard", "BerUpper", "BerSound", "ActiveDepth", "ActiveStack",
               "ActiveMachine", "ActiveSync", "ActiveHard", "ActiveBound", "EnumerableActivity",
               "OracleLabels", "Spectrum", "SpectrumCodes", "SpectrumParameter", "SpectrumResult",
               "Comparison", "DegreePath", "DegreeLink", "DegreeFrame", "DegreeExposure",
               "DegreeLimit", "DegreeParity", "DegreeUpper", "DegreeStrict", "DegreeResult",
               "OracleBase", "OraclePrefix", "OracleStage", "OracleOrder", "OracleJump",
               "OracleHierarchy", "OracleMachine", "TuringBound",
               "HistoryStage", "HistoryLimit", "HistoryDiagonal",
               "MarkFrame", "MarkExposure", "MarkBank", "TuringParity", "TuringCompare",
               "TuringResult", "TuringContrast", "AllBoundsCycle", "AllBounds",
               "PairedLink", "PairedList", "PairedFrame", "PairedDegree",
               "DivergentFloor", "DivergentTests", "DivergentClosure", "DivergentEquality",
               "DivergentCodes", "DivergentCost", "DivergentEnumeration", "DivergentProjection",
               "GenericWords", "GenericDecision", "GenericCover",
               "UniqueRows", "UniqueChoice", "UniqueTower", "UniqueControls",
               "SeriesPath", "SeriesCodes", "SeriesFrame", "SeriesExposure", "SeriesWrap",
               "SeriesParity", "SeriesCompare", "SeriesRefine", "SeriesSelect", "SeriesData",
               "SeriesTapes", "SeriesMirror", "SeriesMirrorTest", "SeriesMirrorActive",
               "SeriesResult", "SeriesControls",
               "TaggedSpine", "TaggedRoute", "TaggedFrame", "TaggedExposure", "TaggedStable",
               "TaggedShows", "TaggedTrack", "TaggedEvidence", "TaggedCompare", "TaggedData",
               "TaggedControls", "MixedSearch", "MixedNeutral", "MixedInert", "MixedWeak",
               "MixedCost", "MixedProjection", "MixedControls",
               "HitData", "RibbonData", "HitSupply", "HitFrame", "HitTwin",
               "HitExposure", "HitStable", "HitShows", "HitTrack", "HitVisible",
               "HitCompare", "HitExamples", "HitColor", "HitSplit", "HitResult",
               "TLCA18",
               "WitnessTable", "WitnessReports", "WitnessPatterns", "WitnessEngine",
               "WitnessAction", "WitnessState", "WitnessLimit", "WitnessAttempts",
               "WitnessGrowth", "WitnessTests", "WitnessCost", "WitnessCompute",
               "WitnessRun", "WitnessDegree", "WitnessInfinite", "WitnessChanges",
               "WitnessLevels", "WitnessSpectrum",
               "TwoBoxes", "TwoReports", "TwoChoice", "TwoTests", "TwoCost",
               "TwoState", "TwoLimit", "TwoAttempts", "TwoRun", "TwoSpectrum")
    for module in modules:
        source = module + ".lean"
        shutil.copyfile(HERE / source, root / source)
        run(*lean, "-o", f".lake/build/lib/lean/{module}.olean", source)
    expected = json.loads((HERE / "axioms.json").read_text())
    local = [n for n in expected if n.startswith("TLCA18.")]
    (root / "Scope.lean").write_text(f"import {modules[-1]}\n" + "".join(
        f"#check {n}\n#print axioms {n}\n" for n in local))
    report += "\n" + output(*lean, "Scope.lean")
    print(report, flush=True)
    audit(report, expected)
    if set(expected) - set(roots + local):
        raise ValueError("Audited declarations missing from export roots")
    policy = json.loads((root / "nanoda.json").read_text())
    if set(policy["permitted_axioms"]) != ALLOWED or policy["unpermitted_axiom_hard_error"] is not True:
        raise ValueError("Unexpected Nanoda policy")
    proof = root / "proof.ndjson"
    with proof.open("wb") as f:
        run("lake", "env", "leanexport", modules[-1], "--", *roots, *local, stdout=f)
    accepted = output("lake", "env", "leanchecker", "--from-export", str(proof))
    print(accepted, flush=True)
    with proof.open("rb") as f:
        nano = run("lake", "env", "nanoda_bin", "nanoda.json", stdin=f,
                   stdout=subprocess.PIPE, text=True).stdout
    print(nano, flush=True)
    count = re.search(r"Checked ([1-9][0-9]*) declarations with no errors", nano)
    if not count or "Lean default kernel accepts the solution" not in accepted:
        raise ValueError("Missing kernel acceptance")
    with proof.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    print(json.dumps(dict(upstream=PIN, lean=version, scope_roots=len(local),
                          upstream_roots=len(roots), audited=len(expected),
                          declarations=int(count[1]), export_sha256=digest,
                          leanchecker="PASS", nanoda="PASS"), sort_keys=True))


if __name__ == "__main__":
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    with tempfile.TemporaryDirectory(prefix="TLCA-18-replay-") as folder:
        verify(Path(folder))
