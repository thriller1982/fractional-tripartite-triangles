from hashlib import sha256
from pathlib import Path
import json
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
    config = json.loads((lean / "comparator.json").read_text(encoding="utf-8"))
    targets = {"fractional_decomposition": "Solution", "fractional_threshold_eq": "Threshold"}
    definitions = ["SufficientAt", "sufficientConstants", "fractionalThreshold"]
    if (config["challenge_module"] != "Challenge" or config["solution_module"] != "Threshold"
            or config["theorem_names"] != ["FractionalTripartite." + n for n in targets]
            or config["definition_names"] != ["FractionalTripartite." + n for n in definitions]
            or set(config["permitted_axioms"]) != allowed):
        raise SystemExit("Unexpected Comparator targets or axiom policy")
    challenge = (lean / "Challenge.lean").read_text(encoding="utf-8")
    for theorem, module in targets.items():
        proof = (lean / f"{module}.lean").read_text(encoding="utf-8")
        pattern = rf"public theorem {theorem}\b.*?:= by"
        matches = re.findall(pattern, challenge, re.S)
        if len(matches) != 1 or matches != re.findall(pattern, proof, re.S):
            raise SystemExit(f"Statement mismatch for {theorem}")
        if matches[0] + "\n  sorry\n" not in challenge:
            raise SystemExit(f"Missing isolated placeholder for {theorem}")
    threshold = (lean / "Threshold.lean").read_text(encoding="utf-8")
    block = r"@\[expose\] public def SufficientAt\b.*?public def fractionalThreshold[^\n]*"
    bodies = re.findall(block, challenge, re.S)
    if len(bodies) != 1 or bodies != re.findall(block, threshold, re.S):
        raise SystemExit("Threshold definitions differ")
    for path in [*lean.glob("*.lean"), *(lean / "Tripartite").rglob("*.lean")]:
        text = path.read_text(encoding="utf-8")
        found = re.findall(r"\b(?:axiom|admit|native_decide|sorry|sorryAx)\b", text)
        if found != (["sorry"] * len(targets) if path == lean / "Challenge.lean" else []):
            raise SystemExit(f"Unexpected proof placeholder or axiom in {path}")
        if re.search(r"\bimport\s+Challenge\b", text):
            raise SystemExit(f"Challenge import in {path}")
    print("Paper hashes, statements, definitions and source checks passed")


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
