# RISC-V model

How each RV64GC instruction used by the library changes the machine state.

## Source

- Model: [RISCV64SHA256.lean](../../lean/Models/RISCV64SHA256.lean), extended by [RISCV64HMACSHA256.lean](../../lean/Models/RISCV64HMACSHA256.lean) and the `Op` types in [Poly1305](../../lean/Proofs/Poly1305/RISCV64Code.lean), [Keccak256](../../lean/Proofs/Keccak256/RISCV64Code.lean), [ChaCha20](../../lean/Proofs/ChaCha20/RISCV64Code.lean) and [AES128CTR](../../lean/Proofs/AES128CTR/RISCV64Code.lean). Decoder: [RISCV64SHA256Decode.lean](../../lean/Models/RISCV64SHA256Decode.lean) and each `decodeChunk`. Fetch: [RISCV64SHA256Fetch.lean](../../lean/Models/RISCV64SHA256Fetch.lean).
- Used by: the `equal` proofs on RISC-V of every function in [sha-256](../reference/sha-256.md), [hmac](../reference/hmac.md), [hkdf](../reference/hkdf.md), [keccak-256](../reference/keccak-256.md), [chacha20](../reference/chacha20.md), [poly1305](../reference/poly1305.md), [chacha20-poly1305](../reference/chacha20-poly1305.md) and [ctr](../reference/ctr.md).

## Assumptions

- Instruction meanings match the RV64GC unprivileged specification: trusted. The model is local and is not checked against another model.
- The decoders read the 32-bit and compressed encodings as the CPU does: trusted.
- Physical CPUs match the model: trusted.
- Register arithmetic wraps at 64 bits and W forms sign extend their 32-bit result: defined in the model.
- Memory is little endian bytes and reuses the imported ARM64 `Memory` type: defined in the model.
- Each fetch, read and write is aligned and permitted: `checkedStep` refuses any other access, and each proof shows that the run reaches its return.
