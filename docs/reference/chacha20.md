# ChaCha20

Stream cipher.

## Contents

### Functions

- [`crypto_chacha20_block`](#function-crypto_chacha20_block): computes one 64-byte key stream block.
- [`crypto_chacha20_xor`](#function-crypto_chacha20_xor): XORs the key stream into bytes.

### Types

- [`ChaCha20Key`](#type-chacha20key): a 32-byte key.
- [`ChaCha20Nonce`](#type-chacha20nonce): a 12-byte nonce.
- [`ChaCha20Counter`](#type-chacha20counter): a 4-byte little-endian block counter.
- [`ChaCha20Block`](#type-chacha20block): one 64-byte key stream block.

## Spec

- Document: [RFC 8439](https://www.rfc-editor.org/rfc/rfc8439), June 2018.
- Section: 2.1 (the quarter round), 2.3 (the block function), 2.4 (the encryption algorithm), with a 32-bit block counter and a 96-bit nonce.

## Function `crypto_chacha20_block`

Computes the ChaCha20 block function for a key, a block counter and a nonce.

### Signature

```
crypto_chacha20_block(key, counter, nonce, block) -> u64 status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `key` | input | pointer to 32 readable bytes |
| `counter` | input | pointer to 4 readable bytes encoding an unsigned little-endian counter |
| `nonce` | input | pointer to 12 readable bytes |
| `block` | output | pointer to 64 writable bytes |

### Caller must

- Align all four pointers to 8 bytes and provide non-wrapping extents. Keep the output separate from every input and the frame. Read-only inputs may overlap each other.
- Supply the linked executable bytes and the platform return link. Keep the output and writable frame separate from borrowed code and read-only literals.
- Preserve borrowed code, input and link bytes and permissions, and keep ambient scheduled accesses outside the writable frame and output. Supply the x86-64 read grant for the 16-byte constant pool at entry + 0x480. Include the RV64 two-byte executable fetch suffix in the supported scalar Sail RAM placement.
- Treat argument addresses, code placement, the stack and return link, and the decision and timing of the call as public. Prepare inputs, invoke the function and use the output in ways that preserve the secrecy of the key, counter and nonce. Disclose key stream bytes only as permitted by the calling protocol.
- On RV64, use the scalar Sail deployment profile and place code, stack and data in ordinary RAM from `0x80000000` through `0xffffffff`. Provide the placement and permissions for every borrowed range and the fetch suffix. The model boundary is described in [the RV64 deployment assumptions](../models/riscv64.md).

### Function does

- Builds the state from the four constant words, eight key words, one counter word and three nonce words in little-endian order.
- Executes ten column-and-diagonal double rounds, adds the starting state and writes all 16 output words in little-endian order.
- Returns the unsigned 64-bit status `CRYPTO_OK` (zero) for every 32-bit counter.
- Restores the stack pointer and preserves the callee-saved platform registers. The ARM64 proof includes x18, SIMD and FPCR. The RV64 proof includes gp, tp and the modeled system registers.

### Function never

- Branches or chooses a data address based on the input bytes, initial output or initial stack contents.
- Writes outside the 64-byte output and its own stack frame.
- Makes a system call or calls another routine.

### Limits

- x86-64 borrows the 8-byte return link and allocates no stack scratch. ARM64 allocates 32 stack bytes. RV64 allocates 96 stack bytes. Use the platform stack alignment at entry.
- Work and the architectural instruction and address trace depend only on the public call geometry. The proof models the architectural trace and does not assert physical timing.

### ABI

- Role: L0. The object-local symbol is `crypto_chacha20_block`, declared in [chacha20.inc](../../include/chacha20.inc).
- In argument order, x86-64 uses `rdi`, `rsi`, `rdx`, `rcx` and returns status in `rax`. ARM64 uses `x0` through `x3` and returns status in `x0`. RV64 uses `a0` through `a3` and returns status in `a0`.

### Proofs

- The result is specified by EthLib’s pinned ChaCha20 block function at commit `784bccaf1632af158cbe8fd7c056137cfd6c47b8`.
- The [typed expected statements](../../tests/runner/lean/ExpectedChaCha20Block.lean) hold for scheduled execution on x86-64, ARM64 and RV64. [x86-64](../../lean/Proofs/ChaCha20/X86BlockEqual.lean) · [ARM64](../../lean/Proofs/ChaCha20/ARM64BlockEqual.lean) · [RV64 Sail](../../lean/Proofs/ChaCha20/RISCV64BlockEqual.lean)

## Function `crypto_chacha20_xor`

XORs the key stream from a block counter on into count bytes, as the RFC 8439 encryption algorithm does.

### Signature

```
crypto_chacha20_xor(key, nonce, counter, source, target, count) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `key` | input | `ChaCha20Key` |
| `nonce` | input | `ChaCha20Nonce` |
| `counter` | input | u32 in a register, the first block counter |
| `source` | input | `count` bytes |
| `target` | output | `count` bytes |
| `count` | input | u64 in a register |

### Caller must

- Keep `target` apart from the inputs.
- Start `source` and `target` at multiples of 8.
- Keep the block counters below 2^32: at most (2^32 - `counter`) * 64 bytes.

### Function does

- Uses block counter `counter` for bytes 0 to 63, `counter` + 1 for bytes 64 to 127, and so on.
- Writes `source` XOR the key stream to `target`.
- Uses only the first `count` mod 64 bytes of the last block.

### Function never

- Branches or picks an address based on key, nonce or data bytes.
- Writes more than `target` and its own stack.
- Makes an OS call.

### Limits

- The complete call uses up to 128 bytes below the entry stack pointer on x86-64, with an additional 8-byte caller return address above that space.
- The complete call uses up to 208 bytes on ARM64 and 272 bytes on RV64, including the nested block call.

### ABI

- Role: L0.
- Symbol: `crypto_chacha20_xor`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `key`, `nonce`, `counter`, `source`, `target`, `count`.

### Proofs

- The `equal` proof establishes the stateless baseline on Linux RV64. [Expected Lean statement](../../lean/Proofs/ChaCha20/RISCV64XorEqual.lean#L290) · [`Crypto.ChaCha20.RISCV64.chacha20_xor.equal`](../../lean/Proofs/ChaCha20/RISCV64XorEqual.lean#L292)

## Type `ChaCha20Key`

A 32-byte ChaCha20 key.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `key` | 32 bytes | The key bytes in RFC 8439 order |

### Rules

- The buffer starts at a multiple of 8.

## Type `ChaCha20Nonce`

A 12-byte nonce.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `nonce` | 12 bytes | The nonce bytes in RFC 8439 order |

### Rules

- The buffer starts at a multiple of 8.
- Noise uses 4 zero bytes, then the 8-byte little-endian message counter.

## Type `ChaCha20Counter`

A four-byte unsigned block counter in little-endian order.

## Type `ChaCha20Block`

One block of key stream.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 4i | `word[i]` | u32 | State word i after the rounds and the final addition |

### Rules

- 64 bytes, at a multiple of 8.

## Test vectors

- The ChaCha20-Poly1305 vectors in [chacha20-poly1305.md](chacha20-poly1305.md): each one checks the key stream through the ciphertext and the Poly1305 key.

## Proofs

- The `equal` statements apply the shared [stateless baseline](../../lean/Proofs/StatelessBaseline.lean) to both common-ABI assembly routines. The [Lean reference](../../lean/Reference/ChaCha20.lean) uses EthLib's [ChaCha20 `block` and `crypt`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/ChaCha20Poly1305.lean).
- The Linux RV64 claims use Sail execution of both routines for safety and modeled timing, including the linked block call from the XOR routine. [RISC-V model and caller assumptions](../models/riscv64.md)

| ISA | Block statement and theorem | XOR statement and theorem | Targets |
|---|---|---|---|
| ARM64 | [`chacha20_block.equal`](../../lean/Proofs/ChaCha20/ARM64BlockEqual.lean) | [`chacha20_xor.equal`](../../lean/Proofs/ChaCha20/ARM64XorEqual.lean) | Linux, Windows and macOS |
| x86-64 | [`chacha20_block.equal`](../../lean/Proofs/ChaCha20/X86BlockEqual.lean) | [`chacha20_xor.equal`](../../lean/Proofs/ChaCha20/X86XorEqual.lean) | Linux, Windows and macOS |
| RV64 | [`chacha20_block.equal`](../../lean/Proofs/ChaCha20/RISCV64BlockEqual.lean) | [`chacha20_xor.equal`](../../lean/Proofs/ChaCha20/RISCV64XorEqual.lean) | Linux |

- The caller establishes the accessible spans, alignment, separation and ownership for each argument and the full stack footprint. The loader maps the recorded entry points, instruction bytes and constants at the checked offsets, with read-only mappings for instructions and constants. The scheduler preserves all borrowed regions at instruction boundaries. Both routines return normally without OS calls or retained buffers.

- Argument and return addresses, the stack pointer, code mapping and byte count are public. The key, nonce, counter and input bytes are secret. The caller controls disclosure of the block or XOR output and protects secret-dependent preparation, invocation timing and use of the result. The timing proof uses the architectural observation and modeled instruction count under a target timing model in which the selected instructions have no additional secret-dependent latency.

- CI gives a routine an `equal` tick after it validates the external statement and dependency pin, axiom audit, fresh kernel replay, and artifacts and tests for every supported OS on that ISA. [Verification scope](../../lean/verification-scope.json).

## Results

<!-- CI generates the tick table for each function here. -->

### `crypto_chacha20_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_chacha20_xor`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
