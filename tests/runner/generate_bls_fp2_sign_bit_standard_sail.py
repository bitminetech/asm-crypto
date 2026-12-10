#!/usr/bin/env python3
"""Generate Sail decoder certificates for the standard Fp2 sign wrapper."""
from pathlib import Path
import argparse
import generate_riscv64_sail_decode as g

raw = "Crypto.BlsFp2SignBit.riscvInstructions"
chunks = f"({raw}.take ({raw}.length - 3))"
legacy = "Crypto.Poly1305.RISCV64.decodeChunk"
image = g.Image("BlsFp2SignBitStandard",
    ("Models.BlsFp2SignBitStandardImage", "Models.RISCV64SailDecodePoly"),
    g.instruction_chunks("BlsFp2SignBitStandard", "riscvInstructions", has_namespace=False)[:-3],
    f"(ChunkImageDecodeAt polyInstruction {legacy} {chunks})",
    f"(fun idx => {legacy} {chunks}[idx]!)", "polyInstruction",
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
print(f"PASS {len(entries)} Sail wrapper instruction certificates")
