# ARM64 round model

How the 30 instructions of one SHA-256 compression round change the state.

## Source

- Model: [ARM64Round.lean](../../lean/Models/ARM64Round.lean).
- Used by: the round fragment proof [Round.lean](../../lean/Proofs/ARM64/Round.lean), the [ARM64 machine model](arm64-machine.md) and the ARM64 `crypto_sha256` `equal` proof.

## Assumptions

- Decoder and instruction meanings match Armv8.0-A for 32-bit ADD with LSL, logical shifted register, EXTR and scaled register LDR W with UXTX: trusted.
- Unsupported encodings fail: defined in the model.
- Memory is a total map from 64-bit addresses to bytes: the proof that uses it confines each access to the caller's regions.
- Address arithmetic wraps modulo 2^64: defined in the model.
