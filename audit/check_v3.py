"""Verify the exact edition-3 manifest, allowing for the archived Lake files and README."""
from pathlib import Path
import hashlib

root = Path(__file__).resolve().parents[1]
manifest = root / "EVIDENCE.sha256"
snapshot = root / "published-v3"
expected = "f56e48e09934a88c5073f414eeef778cce5a4472fc25e9a2d463762c5593e345"
if hashlib.sha256(manifest.read_bytes()).hexdigest() != expected:
    raise SystemExit("The published evidence manifest has changed.")
for line in manifest.read_text().splitlines():
    digest, path = line.split("  ", 1)
    source = (snapshot if path in {"README.md", "lakefile.toml", "lake-manifest.json"} else root) / path
    if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Published evidence mismatch in {source}")
    print(f"{path} OK")
