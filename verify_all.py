#!/usr/bin/env python3
"""Single-command pure-Python 3 verification entrypoint for erdos-41-partial-bounds."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def check_sha256sums():
    sums_path = HERE / "SHA256SUMS.txt"
    checked = 0
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected, rel = line.split(None, 1)
        rel = rel.lstrip("*")
        target = HERE / rel
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual == expected, f"SHA-256 mismatch on {rel}: {actual} != {expected}"
        checked += 1
    print(f"[PASS] SHA256SUMS.txt: {checked} files authenticated.")


def run_script(name: str):
    print(f"\n=== Running {name} ===")
    res = subprocess.run([sys.executable, "-I", "-B", str(HERE / name)], cwd=HERE)
    if res.returncode != 0:
        sys.exit(res.returncode)


def run_negative_tamper_controls():
    print("\n=== Running Negative Tamper Controls (Temporary Isolation) ===")
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        for fname in ("verify_certificate.py", "audit_certificate.py", "global_witness.json"):
            shutil.copy2(HERE / fname, tmp_dir / fname)
        # Inflate claimed F = 20329/10000 to an uncertified 20400/10000 = 51/25
        w_path = tmp_dir / "global_witness.json"
        data = json.loads(w_path.read_text(encoding="utf-8"))
        assert "F" in data, "Expected key 'F' in global_witness.json"
        data["F"] = [51, 25]
        w_path.write_text(json.dumps(data), encoding="utf-8")

        r1 = subprocess.run(
            [sys.executable, "-I", "-B", str(tmp_dir / "verify_certificate.py")],
            cwd=tmp_dir,
            capture_output=True,
            text=True,
        )
        r2 = subprocess.run(
            [sys.executable, "-I", "-B", str(tmp_dir / "audit_certificate.py")],
            cwd=tmp_dir,
            capture_output=True,
            text=True,
        )
        assert r1.returncode != 0, "Tamper control failed: verify_certificate.py accepted inflated target_F!"
        assert r2.returncode != 0, "Tamper control failed: audit_certificate.py accepted inflated target_F!"
    print("[PASS] Both independent verifiers rejected tampered witness (exit != 0).")


def main():
    check_sha256sums()
    run_script("verify_certificate.py")
    run_script("audit_certificate.py")
    run_negative_tamper_controls()
    run_script("pooled_reverse_verify.py")
    run_script("pooled_reverse_audit.py")
    run_script("verify_template_exclusion.py")
    run_script("verify_digit_normality.py")
    run_script("rank_law_verify.py")
    run_script("affine_scarcity_verify.py")
    print("\n=== ALL ERDŐS #41 PARTIAL CERTIFICATES VERIFIED (EXIT 0) ===")


if __name__ == "__main__":
    main()
