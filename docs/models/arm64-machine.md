# ARM64 machine model

How every instruction of the recorded ARM64 SHA-256 code changes the state.

## Source

- Model: [ARM64Machine.lean](../../lean/Models/ARM64Machine.lean).
- Used by: the ARM64 supporting proofs [Machine.lean](../../lean/Proofs/ARM64/Machine.lean), [Memory.lean](../../lean/Proofs/ARM64/Memory.lean) and [Statement.lean](../../lean/Proofs/ARM64/Statement.lean).

## Assumptions

- Decoder and instruction meanings match Armv8.0-A for the SHA-256 instructions: trusted.
- Unsupported or illegal encodings fail: defined in the model.
- Memory is byte addressed, little endian and total, and instructions are fetched from it: the proof that uses it confines each access to the caller's regions.
- External steps between instructions change only memory: `runInterleaved` quantifies over every such change.
- The return flag and the access logs are observations of one call, not CPU registers: defined in the model.
