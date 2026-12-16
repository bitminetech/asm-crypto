#!/usr/bin/env python3
"""Generate Sail decoder certificates for the conforming G2 scalar multiplication wrapper."""
import argparse
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate_riscv64_sail_decode as g

chunks = "Crypto.BlsG2MulProfileImage.riscvInstructions"
legacy = "Crypto.P256.PointMul.RISCV64.decodeChunk"
image = g.Image("BlsG2MulProfile",
    ("Proofs.P256PointMul.Code", "Models.BlsG2MulProfileImage"),
    g.instruction_chunks("BlsG2MulProfile", "riscvInstructions", has_namespace=False),
    f"(ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction {legacy} {chunks})",
    f"(fun idx => {legacy} {chunks}[idx]!)", "Crypto.X25519.Invert.RISCV64.callerInstruction",
    f"some (List.range {chunks}.length)", indexed=True, batch_size=20)
entries = list(image.instructions())
parts = [entries[i:i + 20] for i in range(0, len(entries), 20)]
base = g.ROOT / "lean/Proofs/RISCV64/Generated"
expected = {base / image.module / f"Part{i}.lean": g.part(image, i, part)
            for i, part in enumerate(parts)}
expected[base / (image.module + ".lean")] = g.aggregate(image, len(parts), "Proofs.RISCV64.Generated")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
for path, content in expected.items():
    if args.check:
        if not path.exists() or path.read_text() != content:
            raise SystemExit(f"Generated certificate differs: {path}")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
extra = set((base / image.module).glob("Part*.lean")) - set(expected)
if extra:
    raise SystemExit(f"Unexpected generated parts: {sorted(extra)}")
print(f"PASS {len(entries)} Sail wrapper instruction certificates")
