# ChaCha20-Poly1305

Encrypts and checks data.

## Contents

### Functions

- [`crypto_chacha20_aead_encrypt`](#function-crypto_chacha20_aead_encrypt): encrypts and authenticates.
- [`crypto_chacha20_aead_decrypt`](#function-crypto_chacha20_aead_decrypt): checks and decrypts.

### Constants

- [`CRYPTO_CHACHA20_POLY1305_FAIL`](#constant-crypto_chacha20_poly1305_fail): the status for a tag that does not match.

## Spec

- Document: [RFC 8439](https://www.rfc-editor.org/rfc/rfc8439), June 2018, with the block function of [chacha20.md](chacha20.md) and the MAC of [poly1305.md](poly1305.md).
- Section: 2.6 (the Poly1305 key from block 0), 2.8 (AEAD_CHACHA20_POLY1305), with a 96-bit nonce and a 128-bit tag.
- The ciphertext and the tag travel together as one byte string, C || T, as libp2p's Noise (`Noise_XX_25519_ChaChaPoly_SHA256`) carries them.

## Function `crypto_chacha20_aead_encrypt`

Writes C || T for a plaintext P and additional data A.

### Signature

```
crypto_chacha20_aead_encrypt(key, nonce, plaintext, aad, sealed) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `key` | input | [`ChaCha20Key`](chacha20.md#type-chacha20key) |
| `nonce` | input | [`ChaCha20Nonce`](chacha20.md#type-chacha20nonce) |
| `plaintext` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `aad` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `sealed` | output | [`ByteList`](sha-256.md#type-bytelist) |

### Returns

- `CRYPTO_OK` (unsigned 64-bit zero) means `sealed` contains the ciphertext followed by its 16-byte tag.
- `CRYPTO_BUFFER_TOO_SMALL` (unsigned 64-bit one) means capacity is less than `40 + plaintext.count`. The entire output buffer is unchanged.

### Caller must

- Pass five pointers aligned to at least 8 bytes. Supply 32 readable key bytes, 12 readable nonce bytes, and two valid readable `ByteList` headers and payloads. Each input list has 64-bit little-endian `size`, `offset`, and `count` fields and satisfies `24 ≤ offset ≤ size` and `count ≤ size - offset`.
- Set the first eight bytes of `sealed` to its little-endian capacity, which must be at least eight. Supply those eight readable bytes, grant writable memory for the declared capacity, and grant read access to the ciphertext region when capacity is sufficient. The initial `offset`, `count`, and payload of `sealed` can have arbitrary values.
- Keep the writable stack and output disjoint from each other, the inputs, the linked code and literals, and the caller’s return slot on x86-64. All extents stay within the modeled address space without wrapping. Enter with the core ABI stack alignment and a valid return address. Supply readable and writable private stack for the amount listed below.
- Pass at most 274877906880 plaintext bytes, or `(2^32 - 1) × 64`, so the stream starting at counter 1 stays within the 32-bit counter space. Use each nonce once for a given key.
- Keep addresses and code placement, return target, stack address, byte-list layout and lengths, capacity, and invocation timing public. Protect private data during preparation, execution, and use of results. The status and, on success, the ciphertext and tag may be disclosed. Keep scratch and caller-clobbered register contents private or clear them before disclosing them.
- Across interruptions, preserve the borrowed bytes and the register and return state needed to resume. Honor read, write, and execute grants for the entire call. Supply the checked layout of the encryption routine and each linked callee. On RV64, use the modeled scalar Sail platform with ordinary physical RAM, fit the code and data into the modeled RAM window, and protect the two fetch-suffix bytes past each routine from changes and execute-permission loss.
- Deploy where the admitted instructions have operand-independent timing for the same observations. The deployed loader, memory mappings, and scheduler must implement the stated borrowing and platform contracts.

### Function does

- Checks the output capacity before writing any output.
- Derives the Poly1305 key from the first 32 bytes of ChaCha20 block 0 and encrypts the plaintext beginning at counter 1.
- Computes the tag over `A || pad16(A) || C || pad16(C) || le64(len(A)) || le64(len(C))`.
- Writes `C || T` at byte 24, sets the output offset to 24 and the count to `plaintext.count + 16`, and preserves the capacity field and bytes after the tag.
- Restores the ABI-preserved registers and stack pointer and returns to the caller. The x86-64 return instruction also consumes the caller’s return slot.

### Function never

- Reads outside the borrowed inputs, header and generated ciphertext, stack and return slot, or linked code and constants.
- Writes any output bytes on a short buffer or any bytes outside the written output prefix and writable stack.
- Retains ownership of any pointer or makes a system call.
- Branches or selects memory addresses using key, nonce, plaintext, AAD, or previous stack and output bytes.

### Limits

- Stack: 360 bytes on x86-64 (including its 8-byte return slot), 464 bytes on ARM64 and 544 bytes on RV64, including callees. Scratch may contain private intermediate data after return.
- The instruction budget depends on the public AAD and plaintext lengths and the number of plaintext blocks. The typed claim gives the bound for each ISA.

### ABI

- Role: L2.
- Symbol: `crypto_chacha20_aead_encrypt` (`_crypto_chacha20_aead_encrypt` on macOS).
- Header: [chacha20.inc](../../include/chacha20.inc).
- Convention: the core ABI for each ISA. The arguments are `key`, `nonce`, `plaintext`, `aad`, and `sealed` in that order, passed by address. The result is an unsigned 64-bit status.

### Proofs

- The [typed statement for `equal`](../../tests/runner/lean/ExpectedChaCha20AeadEncrypt.lean) covers 13 linked profiles. It relates the actual first-return execution to [EthLib’s pinned `encrypt`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/ChaCha20Poly1305.lean), including the short-buffer result, bounds, ABI frame, and paired traces through every linked call. RV64 uses Sail execution. ARM64 explicitly frames arbitrary FPCR through the scheduled execution.
- CI requires the independently pinned statement, fresh kernel replay, exact linked artifact identities, and complete checked receipts for ChaCha20 block and XOR and the Poly1305 MAC and its three leaves. [Verification scope](../../lean/verification-scope.json)

## Function `crypto_chacha20_aead_decrypt`

Checks the tag of C || T and writes the plaintext P.

### Signature

```
crypto_chacha20_aead_decrypt(key, nonce, sealed, aad, plaintext) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `key` | input | [`ChaCha20Key`](chacha20.md#type-chacha20key) |
| `nonce` | input | [`ChaCha20Nonce`](chacha20.md#type-chacha20nonce) |
| `sealed` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `aad` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `plaintext` | output | [`ByteList`](sha-256.md#type-bytelist) |

### Returns

The routine evaluates these cases in order.

| Condition | Unsigned 64-bit status | Output |
|---|---|---|
| `sealed.count < 16` | `CRYPTO_CHACHA20_POLY1305_FAIL` (6) | Entire buffer unchanged |
| `plaintext.size < 24 + (sealed.count - 16)` | `CRYPTO_BUFFER_TOO_SMALL` (1) | Entire buffer unchanged |
| The supplied tag differs from the expected 16-byte tag | `CRYPTO_CHACHA20_POLY1305_FAIL` (6) | Entire buffer unchanged |
| The tag matches | `CRYPTO_OK` (0) | Encoded plaintext and unchanged unused tail |

### Caller must

- Pass five pointers aligned to at least 8 bytes. Supply 32 readable key bytes, 12 readable nonce bytes, and readable headers and payloads for two valid `ByteList` inputs. Their `size`, `offset` and `count` fields are little-endian unsigned 64-bit words with `24 ≤ offset ≤ size` and `count ≤ size - offset`.
- Set the first eight bytes of `plaintext` to its little-endian capacity, which must be at least eight. Supply those eight readable bytes and the entire declared writable output extent. The initial offset, count and payload bytes of `plaintext` can have arbitrary values.
- Keep the writable stack and output disjoint from each other, from the input buffers and linked code and literals, and from the caller’s return slot on x86-64. Supply readable and writable stack scratch and enter with the core ABI stack alignment and valid return address. All borrowed extents fit the modeled address space without wrapping.
- Limit the ciphertext preceding the tag to `(2^32 - 1) × 64` bytes (274877906880), so the stream starting at counter 1 fits the 32-bit counter space.
- Keep invocation timing, addresses and code placement, return target, stack address, offsets, lengths and output capacity public. Protect private bytes during preparation, invocation and result handling. After the public length and capacity checks, permit disclosure of the single authentication outcome at the completed tag comparison and release plaintext only on success. Keep scratch and caller-clobbered registers private or clear them before disclosure.
- Preserve the borrowed bytes and the state needed to resume across interruptions. Provide the verified executable layout, including each linked callee, and keep the read, write and execute grants in force. On RV64, use the modeled scalar Sail platform with ordinary physical RAM, place all borrowed regions in the modeled RAM window and preserve the executable two-byte fetch suffix past each routine.
- Use a loader, memory mappings and scheduler that satisfy these borrowing and platform conditions. Deploy on hardware whose admitted instructions have operand-independent timing for the same modeled observations.

### Function does

- Applies the public length and capacity checks before tag computation.
- Derives the Poly1305 key from the first 32 bytes of ChaCha20 block 0. Computes the tag over `A || pad16(A) || C || pad16(C) || le64(len(A)) || le64(len(C))` and compares all 16 supplied tag bytes before choosing whether to decrypt.
- On success, starts ChaCha20 at counter 1 and writes all plaintext bytes at byte 24. Sets the output offset to 24 and count to `sealed.count - 16`. Preserves capacity and all bytes after the plaintext.
- Restores ABI-preserved registers and the stack pointer, and returns to the caller. The x86-64 return instruction consumes the caller’s return slot.

### Function never

- Writes any output byte on a truncated input, insufficient capacity or authentication failure.
- Reads outside the borrowed input headers and payloads, key, nonce, output capacity header, readable stack and return slot, or linked code and literals.
- Writes outside the defined output prefix and writable stack, keeps a pointer after returning, or makes a system call.
- Discloses the key, nonce, AAD, initial scratch or output bytes, or individual tag comparison results through control, addresses or instruction count. For different authentication outcomes, the observation trace agrees up to the branch that releases the completed comparison. For matching outcomes it agrees through return.

### Limits

- Stack: 360 bytes on x86-64 including the 8-byte return slot, 464 bytes on ARM64, 544 bytes on RV64, including callees. Scratch may retain private data.
- Instruction use is bounded in terms of public AAD and ciphertext counts and the number of ciphertext blocks. The typed claim gives the per-ISA bounds.

### ABI

- Role: L2.
- Symbol: `crypto_chacha20_aead_decrypt` (`_crypto_chacha20_aead_decrypt` on macOS).
- Header: [chacha20.inc](../../include/chacha20.inc).
- Convention: the core ABI for each ISA. Pass `key`, `nonce`, `sealed`, `aad`, and `plaintext` by address, in that order. The result is an unsigned 64-bit status.

### Proofs

- The [typed statement for `equal`](../../tests/runner/lean/ExpectedChaCha20AeadDecrypt.lean) covers all 13 linked profiles. It relates the literal routine and its nested executions through first return to [EthLib’s pinned `decrypt`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/ChaCha20Poly1305.lean), including the complete authentication check, status precedence, exact output and unchanged bytes, the ABI and memory frames, and the paired trace through the disclosure boundary. RV64 uses actual Sail execution. ARM64 frames arbitrary FPCR within the schedule and replays the frame separately in a fresh kernel.
- CI checks the independent statement pin, the exact linked artifact identities, fresh kernels and complete checked receipts for ChaCha20 block and XOR and Poly1305 MAC and its three leaves. [Verification scope](../../lean/verification-scope.json)

## Constant `CRYPTO_CHACHA20_POLY1305_FAIL`

Status of `crypto_chacha20_aead_decrypt` when the tag does not match, or `sealed` is shorter than a tag.

## Test vectors

The direct decryption ABI probe runs 2,422 published and independent RFC 8439 vectors on each Linux profile. It covers valid, modified-tag and truncated inputs at five capacities and two layouts. It checks status precedence, complete plaintext, unchanged output on every failure, unchanged tails and inputs, and the register and stack frame.

The direct encryption ABI probe runs published valid vectors and independent RFC 8439 vectors on all five Linux profiles. It uses two input layouts including unaligned payloads and five output capacities per case. It checks exact ciphertext, tag, status, untouched bytes, and the register and stack frame.

- RFC 8439 section 2.8.2 (the AEAD example) and section A.5 (the decryption example)
  - File: [`rfc8439.txt`](https://www.rfc-editor.org/rfc/rfc8439.txt), SHA-256 `25bef70fbf7a07ff45c2fe4cb7c6ce954eac687413d8610603268b4e4415324c`.
  - The generator reads the hex dumps of the two sections.
- Wycheproof ChaCha20-Poly1305, the 256-bit keys with a 96-bit nonce and a 128-bit tag
  - File: [`chacha20_poly1305_test.json`](https://github.com/C2SP/wycheproof/blob/65ca494727a52944c204441c860b039e6786b99b/testvectors_v1/chacha20_poly1305_test.json), SHA-256 `fe61d25f90e1bde4461d00eafe61049e5f29bd999f36b766df9cda90906ad53d`.
  - The invalid cases must give `CRYPTO_CHACHA20_POLY1305_FAIL`.
- Generated cases
  - Plaintexts of 0 to 139 bytes with 0, 1, 15, 16, 17 and 70 bytes of AAD, and of 255, 256, 257, 511, 512, 513, 1000, 1280, 4096, 65535, 65536 and 100000 bytes with 0 and 13 bytes of AAD.
  - Each case again with one bit flipped, which must give `CRYPTO_CHACHA20_POLY1305_FAIL`; `sealed` of 0 to 15 bytes; and a tag checked against other AAD.
  - Expected results: `cryptography` 50.0.2 (OpenSSL), pinned with hashes in [tests/generator/requirements.txt](../../tests/generator/requirements.txt).

## Proofs

- The stateless theorems cover the common-ABI assembly entry points and their linked ChaCha20 and Poly1305 calls. The stateless baseline covers reference conformance, memory safety, concurrent execution, public control and addresses, permitted disclosures, and instruction timing under the caller and target assumptions. [Stateless baseline](../../lean/Proofs/StatelessBaseline.lean)

- The public inputs are pointers, the return address, byte-list offsets and counts, and output capacity. The key, nonce, payload and additional data can be private. Encryption exposes the reference ciphertext and tag. Decryption exposes the authentication result after the public length and capacity checks, and plaintext on success. The caller keeps private stack and caller-clobbered register contents protected and applies this disclosure policy to preparation, invocation timing and use of results.

- The timing argument compares modeled instruction and address traces. The target profile assumes that the admitted instructions have operand-independent timing under the same observations.

- The Lean reference wraps EthLib’s `encrypt` and `decrypt` with the library’s `ByteList` layout and status codes. [Lean reference](../../lean/Reference/Poly1305.lean) · [Pinned EthLib source](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/ChaCha20Poly1305.lean)
- The Linux RV64 claims use Sail execution of both entry points and their linked ChaCha20 and Poly1305 calls for safety and modeled timing. [RISC-V model and caller assumptions](../models/riscv64.md)

| ISA | Statements and proofs | Target artifacts |
|---|---|---|
| ARM64 | [Encrypt](../../lean/Proofs/Poly1305/ARM64EncryptStandard.lean) and [decrypt](../../lean/Proofs/Poly1305/ARM64DecryptStandard.lean) | Linux, Windows, macOS |
| x86-64 | [Encrypt](../../lean/Proofs/Poly1305/X86EncryptStandard.lean) and [decrypt](../../lean/Proofs/Poly1305/X86DecryptStandard.lean) | Linux, Windows, macOS |
| RV64 | [Encrypt](../../lean/Proofs/Poly1305/RISCV64EncryptStandard.lean) and [decrypt](../../lean/Proofs/Poly1305/RISCV64DecryptStandard.lean) | Linux |

- CI populates each `equal` column from its checked proof and the checked callee receipts. [Verification scope](../../lean/verification-scope.json)

## Results

<!-- CI generates the tick table for each function here. -->

### `crypto_chacha20_aead_encrypt`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_chacha20_aead_decrypt`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
