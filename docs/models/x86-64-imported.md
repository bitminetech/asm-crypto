# Imported x86-64 model

How each x86-64 instruction changes the machine state.

## Source

- Model: [x86lean@cb33c2d](https://github.com/bitminetech/x86lean/blob/cb33c2dcb6ccdb6fe8ebab1abef3907e8a74ab6d/X86/Semantics.lean) (`X86.step`), fork branch `lean-4.36`: upstream 2a32a6e plus one line in X86/Theorems.lean, with local decoders in [X86SHA256Decode.lean](../../lean/Models/X86SHA256Decode.lean) and each function's `X86Code.lean` under [lean/Proofs](../../lean/Proofs).
- Used by: the `equal` proofs on x86-64 of every function in [sha-256](../reference/sha-256.md), [hmac](../reference/hmac.md), [hkdf](../reference/hkdf.md), [keccak-256](../reference/keccak-256.md), [chacha20](../reference/chacha20.md), [poly1305](../reference/poly1305.md), [chacha20-poly1305](../reference/chacha20-poly1305.md) and [ctr](../reference/ctr.md).

## Assumptions

- Instruction meanings match user level x86-64: trusted. Upstream checks them against ACL2 x86isa.
- Physical CPUs match the model: trusted.
- The local decoders read the legacy long mode encodings, including REX, ModR/M and SIB, as the CPU does: trusted.
- Bits the Intel manual leaves undefined come from an oracle in the state: defined in the model.
- Memory is byte addressed: the proof that uses it confines each access to the caller's regions.
- Lean 4.36.0 checks the imported files, though upstream uses Lean 4.32.0-rc1: CI replays the proofs in a fresh Lean 4.36.0 kernel.
