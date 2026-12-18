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
- The [typed expected statements for proof ID `equal`](../../tests/runner/lean/ExpectedChaCha20Block.lean) hold for scheduled execution on x86-64, ARM64 and RV64. [x86-64](../../lean/Proofs/ChaCha20/X86BlockEqual.lean) · [ARM64](../../lean/Proofs/ChaCha20/ARM64BlockEqual.lean) · [RV64 Sail](../../lean/Proofs/ChaCha20/RISCV64BlockEqual.lean)

## Function `crypto_chacha20_xor`

XORs the source with the ChaCha20 key stream beginning at the supplied block counter.

### Signature

```
crypto_chacha20_xor(key, nonce, counter, source, count, target) -> u64 status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `key` | input | pointer to 32 readable key bytes |
| `nonce` | input | pointer to 12 readable nonce bytes |
| `counter` | input | pointer to 4 readable bytes encoding the first unsigned little-endian block counter |
| `source` | input | pointer to `count` readable bytes |
| `count` | input | pointer to 8 readable bytes encoding the unsigned little-endian byte count |
| `target` | output | pointer to `count` writable bytes |

### Caller must

- Align all six pointers to 8 bytes and provide non-wrapping extents. Keep the target separate from all inputs and the writable stack. Read-only inputs may overlap one another.
- Supply an initial counter and length for which `counter + ceil(count / 64) ≤ 2^32`. The maximum length is `(2^32 - counter) * 64` bytes. A zero-length call is valid for every counter.
- Supply executable linked XOR and ChaCha20 block bytes and the platform return link. Keep the writable stack and output separate from borrowed code, input, literal and return-link bytes.
- Preserve borrowed bytes and permissions throughout the call. Keep ambient scheduled accesses outside the writable stack and output. Supply the x86-64 read grant for the nested block's 16-byte constant pool at the block entry plus `0x480`.
- Treat the byte count, buffer addresses, code placement, stack pointer, return link, and the decision and timing of the call as public. Protect secret material during preparation and output handling. Disclose target bytes only as permitted by the calling protocol.
- On RV64 use the scalar Sail deployment profile with code, stack and buffers in ordinary RAM from `0x80000000` through `0xffffffff`. Include the two-byte executable fetch suffix following each linked routine in the Sail placement. See the [RV64 deployment assumptions](../models/riscv64.md).

### Function does

- Generates each needed 64-byte key stream block using the supplied counter and successive counter values. Uses the first `count mod 64` bytes if the final block is partial.
- Writes all `count` output bytes and returns unsigned 64-bit `CRYPTO_OK` (zero).
- Restores the entry stack and the platform's callee-saved state. On x86-64 the hardware return also consumes the 8-byte return link.

### Function never

- Branches or chooses data addresses based on the key, nonce, counter, source bytes, initial output contents or initial stack contents.
- Writes outside the target and the call's own stack.
- Makes a system call.

### Limits

- The complete call uses at most 128 bytes below the entry stack pointer on x86-64, 208 bytes on ARM64 and 272 bytes on RV64. These bounds include the nested block call. x86-64 also reads the 8-byte return link at the entry stack pointer.
- The architectural instruction and address trace depends only on the public call geometry and byte count.

### ABI

- Role: L0. The object-local symbol is `crypto_chacha20_xor`, declared in [chacha20.inc](../../include/chacha20.inc). It calls `crypto_chacha20_block`.
- In argument order x86-64 uses `rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9` and returns the status in `rax`. ARM64 uses `x0` through `x5` and returns the status in `x0`. RV64 uses `a0` through `a5` and returns the status in `a0`.

### Proofs

- [EthLib’s ChaCha20 encryption](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/ChaCha20Poly1305.lean) specifies the output at commit `784bccaf1632af158cbe8fd7c056137cfd6c47b8`.
- The [typed expected statements for proof ID `equal`](../../tests/runner/lean/ExpectedChaCha20Xor.lean) cover the linked buffer entry through the first return, the output bytes and status, the platform ABI and paired schedules with arbitrary confidential inputs. The RV64 statement includes Sail execution for the entire call. [x86-64](../../lean/Proofs/ChaCha20/X86XorStandard.lean) · [ARM64](../../lean/Proofs/ChaCha20/ARM64XorStandard.lean) · [RV64 Sail](../../lean/Proofs/ChaCha20/RISCV64XorStandard.lean)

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

- The direct XOR runner checks RFC 8439 §2.4.2 and generated cases across full and partial blocks, zero lengths and the final counter. [XOR vector generator](../../tests/generator/chacha20_xor.py)

- The ChaCha20-Poly1305 vectors in [chacha20-poly1305.md](chacha20-poly1305.md): each one checks the key stream through the ciphertext and the Poly1305 key.

## Proofs

- Proof ID [`equal` for ChaCha20 XOR](../../tests/runner/lean/ExpectedChaCha20Xor.lean) and proof ID [`equal` for ChaCha20 block](../../tests/runner/lean/ExpectedChaCha20Block.lean) state the expected machine conditions and results.
- The `equal` statements apply the shared [stateless baseline](../../lean/Proofs/StatelessBaseline.lean) to both common-ABI assembly routines. The [Lean reference](../../lean/Reference/ChaCha20.lean) uses EthLib's [ChaCha20 `block` and `crypt`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/ChaCha20Poly1305.lean).
- The Linux RV64 claims use Sail execution of both routines for safety and modeled timing, including the linked block call from the XOR routine. [RISC-V model and caller assumptions](../models/riscv64.md)

| ISA | Block statement and theorem | XOR statement and theorem | Targets |
|---|---|---|---|
| ARM64 | [`chacha20_block.equal`](../../lean/Proofs/ChaCha20/ARM64BlockEqual.lean) | [`chacha20_xor.equal`](../../lean/Proofs/ChaCha20/ARM64XorStandard.lean) | Linux, Windows and macOS |
| x86-64 | [`chacha20_block.equal`](../../lean/Proofs/ChaCha20/X86BlockEqual.lean) | [`chacha20_xor.equal`](../../lean/Proofs/ChaCha20/X86XorStandard.lean) | Linux, Windows and macOS |
| RV64 | [`chacha20_block.equal`](../../lean/Proofs/ChaCha20/RISCV64BlockEqual.lean) | [`chacha20_xor.equal`](../../lean/Proofs/ChaCha20/RISCV64XorStandard.lean) | Linux |

- The caller establishes the accessible spans, alignment, separation and ownership for each argument and the full stack footprint. The loader maps the recorded entry points, instruction bytes and constants at the checked offsets and supplies their required execution and read grants. The scheduler preserves all borrowed regions at instruction boundaries. Both routines return normally without OS calls or retained buffers.

- Argument and return addresses, the stack pointer, code mapping and byte count are public. The key, nonce, counter and input bytes are secret. The caller controls disclosure of the block or XOR output and protects secret-dependent preparation, invocation timing and use of the result. The timing proof uses the architectural observation and modeled instruction count under a target timing model in which the selected instructions have no additional secret-dependent latency.

- CI gives a routine an `equal` tick after it validates the external statement and dependency pin, axiom audit, fresh kernel replay, and artifacts and tests for every supported OS on that ISA. [Verification scope](../../lean/verification-scope.json).

## Results

<!-- CI generates the tick table for each function here. -->

### `crypto_chacha20_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_chacha20_xor`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
