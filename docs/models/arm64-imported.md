# Imported ARM64 model

How each ARM64 instruction changes the machine state.

## Source

- Model: [code-verification@b0f729a](https://github.com/google-deepmind/code-verification/tree/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64/Trusted/ISA), imported unchanged through [ARM64.lean](../../lean/Models/ARM64.lean).
- Used by: the `equal` proofs on ARM64 of every function in [sha-256](../reference/sha-256.md), [hmac](../reference/hmac.md), [hkdf](../reference/hkdf.md), [keccak-256](../reference/keccak-256.md), [chacha20](../reference/chacha20.md), [poly1305](../reference/poly1305.md), [chacha20-poly1305](../reference/chacha20-poly1305.md) and [ctr](../reference/ctr.md).

## Assumptions

- Instruction meanings and decoder match Armv8.0-A: trusted. Upstream checks them against Unicorn, Sail and the Arm ASL specification.
- Physical CPUs match the model: trusted.
- No instruction is replaced by a hook: the program has no extern or override hooks, and a supervisor call faults.
- The model runs one thread at EL0: the dynamic environment proofs compose the permitted interleavings.
- Linux, Windows and macOS load the code as the model expects: the [ARM64 platform profile](arm64-platform-profile.md) and the artifact checks.
- Lean 4.29.1 checks the imported files, though upstream uses Lean 4.34.0: CI replays the proofs in a fresh Lean 4.29.1 kernel.
