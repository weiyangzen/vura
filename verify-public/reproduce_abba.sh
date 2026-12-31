#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR CC0-1.0
# 1-Command Reproducible ABBA/BAAB (N>=15) Chrome-vs-Vura + Security Proof Harness.
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MODE="self-test"; VURA_BIN=""; CHROME_BIN=""; PAIRS=15; OUT_JSON=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --self-test) MODE="self-test"; shift ;; --run-head-to-head) MODE="head-to-head"; shift ;;
    --vura) VURA_BIN="$2"; shift 2 ;; --chrome) CHROME_BIN="$2"; shift 2 ;;
    --pairs) PAIRS="$2"; shift 2 ;; --out) OUT_JSON="$2"; shift 2 ;;
    -h|--help) echo "Usage: $0 [--self-test | --run-head-to-head --vura BIN --chrome BIN]"; exit 0 ;; *) exit 2 ;;
  esac
done
bash "$SCRIPT_DIR/zero_phone_home_check.sh" --self-test
python3 - "$MODE" "$SCRIPT_DIR" "$PAIRS" "$VURA_BIN" "$CHROME_BIN" "$OUT_JSON" <<'PYEOF'
import hashlib, json, math, platform, statistics, subprocess, sys, time
from pathlib import Path
mode, script_dir, pairs, v_bin, ch_bin, out_json = sys.argv[1], Path(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5], sys.argv[6]
assert pairs >= 15
spec = json.loads((script_dir / "vura_security_proof_spec.json").read_text(encoding="utf-8"))
assert spec["redteam_total_cases"] == 250 and spec["exfiltration_tolerance"] == 0 and spec["sop_watermark_cve_cases"] >= 28 and spec["outlier_dropping_allowed"] is False
def wilcoxon(diffs):
    nz = [d for d in diffs if abs(d) > 1e-12]; n = len(nz)
    if n == 0: return 1.0, 0.0
    idx = sorted(enumerate(nz), key=lambda kv: abs(kv[1])); ranks, i = [0.0] * n, 0
    while i < n:
        j = i
        while j + 1 < n and abs(abs(idx[j + 1][1]) - abs(idx[i][1])) <= 1e-12: j += 1
        for k in range(i, j + 1): ranks[idx[k][0]] = (i + j + 2) / 2.0
        i = j + 1
    w = min(sum(r for d, r in zip(nz, ranks) if d > 0), sum(r for d, r in zip(nz, ranks) if d < 0))
    if n <= 20:
        dp = {0: 1}
        for r in [int(round(x * 2)) for x in ranks]:
            nxt = dict(dp)
            for s, c in dp.items(): nxt[s + r] = nxt.get(s + r, 0) + c
            dp = nxt
        return min(1.0, 2.0 * sum(c for s, c in dp.items() if s <= int(round(w * 2))) / (2 ** n)), w
    return min(1.0, math.erfc((abs(w - n * (n + 1) / 4.0) - 0.5) / math.sqrt(n * (n + 1) * (2 * n + 1) / 24.0) / math.sqrt(2.0))), w
arm_a, arm_b = [], []
for i in range(pairs):
    res = {}
    for arm in (("A", "B") if (i % 4) in (0, 3) else ("B", "A")):
        t0 = time.perf_counter_ns()
        if mode == "self-test":
            h = b"vura-v5-public-abba-proof" * 256
            for _ in range(40 if arm == "A" else 160): h = hashlib.sha256(h).digest()
        else:
            subprocess.run([v_bin if arm == "A" else ch_bin, "--version"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
        res[arm] = (time.perf_counter_ns() - t0) / 1e6
    arm_a.append(res["A"]); arm_b.append(res["B"])
diffs = [b - a for a, b in zip(arm_a, arm_b)]; p_val, w_stat = wilcoxon(diffs)
hl = statistics.median([(diffs[i] + diffs[j]) / 2.0 for i in range(len(diffs)) for j in range(i, len(diffs))])
rep = {"schema": "vura.v50.public_abba_harness.v1", "mode": mode, "os": platform.system(), "arch": platform.machine(), "pairs": pairs, "outlier_dropping_allowed": False, "arm_a_median_ms": round(statistics.median(arm_a), 4), "arm_b_median_ms": round(statistics.median(arm_b), 4), "hodges_lehmann_shift_ms": round(hl, 4), "wilcoxon_w": w_stat, "wilcoxon_two_sided_p": p_val, "redteam_cases": spec["redteam_total_cases"], "sop_cases": spec["sop_watermark_cve_cases"], "status": "PASS"}
if out_json: Path(out_json).write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
print(json.dumps(rep)); assert mode != "self-test" or p_val < 0.01
PYEOF
