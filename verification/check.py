from hashlib import sha256
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
lean = root / "Lean"
names = {"fractional_decomposition", "half_partSize", "half_regular", "half_obstruction",
         "endpoint_sufficient", "arbitrarily_large_obstructions", "fractional_threshold_eq"}
allowed = {"propext", "Classical.choice", "Quot.sound"}


def check_sources():
    for ext, digest in {
        "pdf": "19e62a1113cadabff5d723cade2315b35c0906587ec0c54e4dc58dd63557a423",
        "tex": "03a982643e6538eb7ce525a16bad77dec94ccbee580b75e346035179df8488f9",
    }.items():
        if sha256((root / f"fractional-tripartite-triangles.{ext}").read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Original {ext} changed")
    statements = []
    for module in ("Challenge", "Solution"):
        text = (lean / f"{module}.lean").read_text(encoding="utf-8")
        matches = re.findall(r"public theorem fractional_decomposition\b.*?:= by", text, re.S)
        if len(matches) != 1:
            raise SystemExit(f"Expected one statement in {module}")
        statements.append(matches[0])
    if statements[0] != statements[1]:
        raise SystemExit("Challenge and Solution differ")
    for path in [*lean.glob("*.lean"), *(lean / "Tripartite").rglob("*.lean")]:
        text = path.read_text(encoding="utf-8")
        found = re.findall(r"\b(?:axiom|admit|native_decide|sorry|sorryAx)\b", text)
        if found != (["sorry"] if path == lean / "Challenge.lean" else []):
            raise SystemExit(f"Unexpected proof placeholder or axiom in {path}")
        if re.search(r"\bimport\s+Challenge\b", text):
            raise SystemExit(f"Challenge import in {path}")
    print("Paper hashes, statement and source checks passed")


def check_axioms(path):
    text = path.read_text(encoding="utf-8")
    entries = re.findall(r"'FractionalTripartite\.(\w+)'\s+depends on axioms:\s*\[([^\]]*)\]", text)
    if len(entries) != len(names) or {name for name, _ in entries} != names:
        raise SystemExit("Missing or duplicate axiom reports")
    for name, axioms in entries:
        extra = {a.strip() for a in axioms.split(",")} - allowed
        if extra:
            raise SystemExit(f"{name} uses unexpected axioms {extra}")
    print(f"All {len(names)} axiom reports passed")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check_sources()
    else:
        check_axioms(Path(sys.argv[1]))
