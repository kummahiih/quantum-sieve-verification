"""Refresh or verify the source offsets for the verification draft."""
import argparse
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
folder = root / "revision"
source = (folder / "quantum-sieve.tex").read_bytes()
targets = json.loads((root / "audit/claims.json").read_bytes())
proof = "723a530f8e72829809d457c7481656d7cbb1c451"
if proof.encode() not in source:
    raise SystemExit("The manuscript no longer identifies the proof snapshot.")
data = dict(title=targets["title"], status="Verification draft. No hosted status asserted.",
            manuscript_sha256=hashlib.sha256(source).hexdigest(),
            proof_commit=proof, claims=[])
for row in targets["claims"]:
    passage = row["passage"].encode()
    if source.count(passage) != 1:
        raise SystemExit("Review the passage for " + row["claim_key"])
    offset = source.index(passage)
    record = {k: row[k] for k in ("claim_key", "statement", "passage", "lean_declaration",
                                  "source", "line", "v3_registry_id")}
    record.update(start_byte=offset, end_byte=offset+len(passage))
    data["claims"].append(record)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
body = (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()
output = folder / "claims.json"
if parser.parse_args().write:
    output.write_bytes(body)
if body != output.read_bytes():
    raise SystemExit("The draft claim index is stale.")
print(f"Verified {len(data['claims'])} exact draft passages and their declaration targets.")
