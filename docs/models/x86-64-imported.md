# Imported x86-64 model

How each x86-64 instruction changes the machine state.

## Source

- Model: [x86lean@2a32a6e](https://github.com/jyh/x86lean/blob/2a32a6ec0b5ddfe625f3720ac647082830390917/X86/Semantics.lean) (`X86.step`), imported unchanged, with local decoders in [X86SHA256Decode.lean](../../lean/Models/X86SHA256Decode.lean) and each function's `X86Code.lean` under [lean/Proofs](../../lean/Proofs).
- Used by: the `equal` proofs on x86-64 of every function in [sha-256](../reference/sha-256.md), [hmac](../reference/hmac.md), [hkdf](../reference/hkdf.md), [keccak-256](../reference/keccak-256.md), [chacha20](../reference/chacha20.md), [poly1305](../reference/poly1305.md), [chacha20-poly1305](../reference/chacha20-poly1305.md) and [ctr](../reference/ctr.md).

## Assumptions

- Instruction meanings match user level x86-64: trusted. Upstream checks them against ACL2 x86isa.
- Physical CPUs match the model: trusted.
- The local decoders read the legacy long mode encodings, including REX, ModR/M and SIB, as the CPU does: trusted.
- Bits the Intel manual leaves undefined come from an oracle in the state: defined in the model.
- Memory is byte addressed: the proof that uses it confines each access to the caller's regions.
- Lean 4.36.0 checks the imported files, though upstream uses Lean 4.32.0-rc1: CI replays the proofs in a fresh Lean 4.36.0 kernel.
