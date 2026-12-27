#!/usr/bin/env python3
"""Compare the published v3 bytes with saved certXiv evidence. No network or Lean needed.

Pass a Git clone containing the v3 commit, the edition evidence JSON and the
GitHub Actions report JSON. This checks metadata, not mathematical equivalence.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

SHA = "1baefa89b7eceb79ac48fecfc4ed6476cc73d911"
JOB = "job-3bc7e07e1fdb"
ROOT = "9ae2d0e36e08b3136546055eaf330de224dcf16ac9c494511da927013a6863c5"


def require(condition, label):
    if not condition:
        raise SystemExit(f"Unexpected v3 evidence for {label}")


def index(rows):
    by_key = {row["claim_key"]: row for row in rows}
    require(len(by_key) == len(rows), "claim key uniqueness")
    return by_key


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("edition_json", type=Path)
    parser.add_argument("report_json", type=Path)
    args = parser.parse_args()

    def source(path):
        return subprocess.check_output(["git", "-C", str(args.repo), "show", f"{SHA}:{path}"])

    edition = json.loads(args.edition_json.read_bytes())
    report = json.loads(args.report_json.read_bytes())
    require(edition["paper_id"] == "certxiv:2612.00131" and edition["version"] == 3, "edition")
    require(edition["source_commit_sha"] == report["commit_sha"] == SHA, "published commit")
    require(report["merkle_root"] == ROOT and report["lean_kernel_replayed"] and
            report["status"] == "verified" and report["earned_tcb"] == "TCB-0", "replay")
    require(any(j["job_id"] == JOB and j["commit_sha"] == SHA and j["earned_tcb"] == "TCB-0"
                for j in edition["replays"]), "edition replay list")
    tex = source("paper/quantum-sieve.tex")
    pdf = source("paper/quantum-sieve.pdf")
    require(hashlib.sha256(tex).hexdigest() == edition["manuscript_sha256"], "TeX digest")
    require(hashlib.sha256(pdf).hexdigest() == edition["pdf_sha256"], "PDF digest")

    declarations = [s.split("\t")[0] for s in source("DECLARATIONS.tsv").decode().splitlines()[1:]]
    names = list(dict.fromkeys(d.rsplit(".", 1)[-1] for d in declarations))
    require(len(declarations) == len(set(declarations)) == 244 and len(names) == 240,
            "v3 declaration counts")
    require(report["inspection"]["lean_theorems"] == names[:50], "inspection list")
    author = index(json.loads(source("claims.json"))["claims"])
    registered = index(edition["claim_records"])
    kernel = index(report["claims"])
    checks = index(edition["declaration_checks"])
    require(len(author) == 11 and len(registered) == 26 and list(kernel) == names[:15] and
            checks.keys() == kernel.keys() and registered.keys() == author.keys() | kernel.keys(),
            "26 claims, 11 author mappings and 15 standing checks")
    differing = set()
    for key, row in registered.items():
        evidence = row["evidence"]
        require(evidence["version"] == 3 and evidence["manuscript_sha256"] == edition["manuscript_sha256"],
                f"{key} edition")
        if key in kernel:
            checked = checks[key]
            require(checked["declaration"] == row["lean_declaration"] == key and
                    checked["checker"] == row["verifier_kind"] == "lean4-kernel" and
                    checked["job_id"] == JOB and row["verified"] and
                    any(c["checked_declaration"] == key and c["status"] == "verified"
                        and c["job_id"] == JOB and c["commit_sha"] == SHA
                        and c["artifact_sha256"] == ROOT for c in evidence["checks"]),
                    f"{key} direct check")
            matches = [d for d in declarations if d.rsplit(".", 1)[-1] == key]
            print(row["id"], "kernel", key, ", ".join(matches))
            continue
        local = author[key]
        require(not row["verified"] and not evidence.get("checks") and
                row["verifier_kind"] == "author-mapping", f"{key} standing")
        require(local["statement"] == row["statement"] and
                local["lean_declaration"] == row["lean_declaration"] and
                (row["lean_declaration"] is None or row["lean_declaration"] in declarations),
                f"{key} mapping")
        p = evidence["passage"]
        require(evidence["passage_status"] == "exact" and
                tex[p["start_byte"]:p["end_byte"]] == p["quote"].encode() == local["passage"].encode(),
                f"{key} passage bytes")
        require(local["prerequisites"] == [d["key"] for d in evidence["dependencies"]] and
                set(local["supporting_references"]) == {r["key"] for r in evidence["references"]},
                f"{key} prerequisites and citations")
        if local["assumptions"] != evidence["assumptions"]:
            differing.add(key)
        print(row["id"], "author", key, row["lean_declaration"] or "unmapped",
              "assumptions differ" if key in differing else "assumptions match")
    require(differing == {k for k, c in author.items() if c["lean_declaration"] is None}
            and len(differing) == 8, "eight differences in assumption wording")
    print("v3 metadata matches the observed inventory. No proof replay performed by this script.")


if __name__ == "__main__":
    main()
