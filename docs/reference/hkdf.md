# HKDF-SHA-256

Key derivation.

## Contents

### Functions

- [`crypto_hkdf_extract`](#function-crypto_hkdf_extract): makes a pseudorandom key from a salt and input key material.
- [`crypto_hkdf_expand`](#function-crypto_hkdf_expand): expands a pseudorandom key into output key material.

### Types

- [`HkdfScratch`](#type-hkdfscratch): the workspace for the inner hashes.
- [`Length`](#type-length): the number of output bytes.

### Constants

- [`CRYPTO_HKDF_LENGTH`](#constant-crypto_hkdf_length): the status for a length above 8160.
- [`CRYPTO_HKDF_EXPAND_SCRATCH`](#constant-crypto_hkdf_expand_scratch): the fixed part of the expand scratch size.

## Spec

- Document: [RFC 5869](https://www.rfc-editor.org/rfc/rfc5869), May 2010, with Hash = SHA-256 and HashLen = 32.
- Section: 2.2 (HKDF-Extract) and 2.3 (HKDF-Expand).

## Reference

The [Lean reference](../../lean/Reference/HKDFSHA256.lean) follows [EthLib HKDF](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Hash/Hkdf.lean). Expand agrees with the raw upstream call for PRKs of at least 32 bytes. For shorter PRKs, the assembly API accepts the original key and the Lean bridge supplies a zero-padded 32-byte key to EthLib. Padding preserves the 64-byte normalized HMAC key. The raw upstream call on a short key returns `keyTooShort` with the supplied PRK length, even if the requested length exceeds 8160. The assembly checks the requested length first. [Lean reference bridge](../../lean/Proofs/HKDFSHA256/ExpandReference.lean)

## Function `crypto_hkdf_extract`

Computes the 32-byte RFC 5869 PRK with HMAC-SHA-256 keyed by the salt.
An empty ByteList salt gives the same zero-padded 64-byte HMAC K0 as a salt of 32 zero bytes.
Long salts are hashed by the same profile's linked SHA-256 routine.

### Signature

```
crypto_hkdf_extract(salt, ikm, scratch, prk) -> u64
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `salt` | input | Pointer to a read-only [ByteList](sha-256.md#type-bytelist) |
| `ikm` | input | Pointer to a read-only [ByteList](sha-256.md#type-bytelist) |
| `scratch` | scratch | Pointer to an exclusive [HmacScratch](hmac.md#type-hmacscratch) |
| `prk` | output | Pointer to 32 exclusive bytes |

### Returns

- `CRYPTO_OK` (`0`) with the PRK in `prk` and the prepared HMAC inner ByteList in the scratch prefix. Byte offsets 8, 16 and 24 hold its size `capacity - 8`, offset `24` and count `64 + ikm.count`. The data begins at scratch byte 32 with the 64-byte XOR of K0 and ipad, immediately followed by exactly `ikm.count` bytes. The original capacity word and every byte at or beyond scratch offset `96 + ikm.count` are preserved.
- `CRYPTO_BUFFER_TOO_SMALL` (`1`) if `capacity < 96 + ikm.count`. All scratch bytes and all 32 PRK bytes retain their original values.

### Caller must

- Supply four 8-byte-aligned buffers. Each salt and IKM ByteList has three little-endian u64 header words for size, offset and count. Supply an independently readable, nonwrapping extent at least as large as the encoded size. Require `24 ≤ offset ≤ size`, `offset % 8 = 0`, and `count ≤ size - offset`. Salt count is below `2^61`, and IKM count is below `2^61 - 64`.
- Provide readable and writable scratch of the capacity stored in its first u64, with `8 ≤ capacity < 2^64`, and writable PRK storage. The inputs may share read-only storage. Keep scratch, PRK and the active stack mutually disjoint and away from inputs and linked code. On x86-64 provide a readable canonical incoming return slot and canonical return target, with the slot disjoint from scratch and PRK. Clear DF before entry.
- Supply the profile's exact linked executable extract, HMAC entry, key and finish images and readable/executable SHA-256 image including literals. Follow the recorded relative placement and alignment. A borrowed region retains its cells and permissions between retired steps. An independent thread may read shared bytes and use unrelated storage. It cannot read exclusive bytes or write, release or change protection on borrowed bytes.
- Treat input bytes, intermediate HMAC material, scratch contents and the PRK as secret. Addresses, offsets, counts, capacity, call occurrence, return target and status are public. Prepare secret buffers and choose invocation timing without disclosing secret values. Protect PRK, scratch and private stack contents during and after return, and manage any subsequent publication or erasure.
- Select a profile with the required instruction features. The RV64 Sail statement uses an RV64GC scalar machine-mode board with bare translation, PMP disabled, and valid borrowed RAM at addresses from `0x80000000` through `0xffffffff`. It includes the actual two-byte mapped suffix following each compressed return. The instruction and address proofs assume the deployed instruction latency and memory system obey the platform timing contract.

### Function does

- Saves its private return state and calls the exact same-profile `crypto_hmac_sha256(salt, ikm, scratch, prk)` with the original argument registers. It forwards the result status and restores the caller's return state.
- Executes a public short-buffer check before preparing any inner bytes. For a successful call, the HMAC entry uses its linked key and finish helpers, including SHA-256 on long salts and both digest phases.

### Function never

- Writes outside the private stack, the exact scratch prefix and the PRK.
- Keeps pointers after return or invokes the OS.

### Limits

| ISA | Scalar stack bytes | SHA-extension stack bytes | Local retired instructions |
|---|---:|---:|---:|
| x86-64 | 848 | 480 | 4 |
| ARM64 | 816 | 528 | 5 |
| RV64GC | 912 | | 6 |

These bounds include the HMAC and nested callee frames. The x86-64 bounds include the incoming return address. The wrapper adds the local instruction count above to the same-profile HMAC trace.

### ABI

- Role: L2.
- Symbol: `crypto_hkdf_extract` (`_crypto_hkdf_extract` on macOS).
- Convention: the core ABI for each ISA under ARCHITECTURE.md §6, including on Windows.
- Argument order: `salt`, `ikm`, `scratch`, `prk`.

| ISA | Arguments | u64 result | Preserved |
|---|---|---|---|
| x86-64 | RDI, RSI, RDX, RCX | RAX | RBX, RBP, R12–R15, stack discipline, FS/GS base, MXCSR, MMX and DF |
| ARM64 | X0–X3 | X0 | X18–X29, LR, SP, V8–V15, FPCR, FPSR, TPIDR_EL0 |
| RV64GC | A0–A3 | A0 | S0–S11, RA, SP, GP, TP and modeled Sail system registers |

### Proofs

- [`equal`](../../lean/Proofs/HKDFSHA256/ExtractAllEqual.lean) reaches the actual first wrapper return on all 13 profiles. Linux, Windows and macOS each cover ARM64 scalar and FEAT_SHA256 and x86-64 scalar and SHA-NI. Linux also covers RV64GC Sail execution. [Typed ARM64 and x86-64 statements](../../tests/runner/lean/ExpectedHKDFExtract.lean), [typed RV64 Sail statement](../../tests/runner/lean/ExpectedHKDFExtractRV.lean)
- Independent schedules from two admitted states with equal public arguments produce equal retired instruction and memory-address traces and return destinations, independent of salt and IKM bytes. The proof checks the literal return status and every permitted output and scratch byte, the ABI and frame, and the absence of races over permitted borrows. The ARM64 replay separately checks arbitrary FPCR and preservation of platform registers.
- The checker verifies the wrapper's exact relocation to the same-profile HMAC entry, the nested HMAC helper and SHA-256 images, the full typed closure, official and independently generated vectors on five Linux profiles, direct ABI and guard-byte cases, and fresh trust-0 kernel replay.

## Function `crypto_hkdf_expand`

Computes OKM, the first `length` bytes of T(1) || T(2) || ..., with T(i) = HMAC-SHA-256(PRK, T(i - 1) || info || i) and T(0) empty.

### Signature

```
crypto_hkdf_expand(prk, info, length, scratch, okm) -> u64
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `prk` | input | Pointer to a read-only [ByteList](sha-256.md#type-bytelist) |
| `info` | input | Pointer to a read-only [ByteList](sha-256.md#type-bytelist) |
| `length` | input | Pointer to a read-only [Length](#type-length) |
| `scratch` | scratch | Pointer to an exclusive [HkdfScratch](#type-hkdfscratch) |
| `okm` | output | Pointer to an exclusive [ByteList](sha-256.md#type-bytelist) |

### Returns

- `CRYPTO_HKDF_LENGTH` (`2`) if `length > 8160`. Scratch and OKM retain every original byte, regardless of their capacities.
- `CRYPTO_BUFFER_TOO_SMALL` (`1`) if `length ≤ 8160` and scratch capacity is below `129 + info.count` or OKM capacity is below `24 + length`. Scratch and OKM retain every original byte.
- `CRYPTO_OK` (`0`) otherwise. OKM retains its size word, gains offset 24 and count `length`, and receives exactly `length` bytes starting at byte 24. Bytes at or beyond `24 + length` retain their original values. Scratch retains its size word and all bytes at or beyond `129 + info.count`.

### Caller must

- Supply five 8-byte-aligned pointers. For each input ByteList, supply an independently readable, nonwrapping extent at least as large as its encoded size. Supply `24 ≤ offset ≤ size`, `offset % 8 = 0`, and `count ≤ size - offset`, with PRK count below `2^61` and info count below `2^61 - 97`. Shared input storage is permitted.
- Provide readable and writable scratch and writable OKM with readable size words. Store the true capacities in those words and supply at least eight bytes per buffer. Keep scratch, OKM and the active stack mutually disjoint and away from inputs and linked code. On x86-64, provide a readable canonical incoming return slot disjoint from writable buffers and a canonical return target, and clear DF before entry.
- Make the selected profile's linked expand and HMAC helper instructions executable, and the SHA-256 image and its literals readable and executable. Respect the linked placement and alignment. Borrowed cells and permissions stay stable between instructions. Independent threads may read shared buffers and use unrelated storage. They may not access exclusive buffers or write, release or change protection on borrowed storage.
- Protect PRK and info bytes, temporary material, scratch, private stack contents and OKM. Addresses, offsets, counts, capacities, requested length, invocation and status are public. Prepare the buffers and time the invocation without disclosing secret values. Manage subsequent access to, publication of or erasure of secret material.
- Select a profile with the required instruction features and the platform latency and memory behavior required for secret-independent timing. RV64 Sail uses an RV64GC scalar machine-mode board with bare translation, PMP disabled, ordinary RAM from `0x80000000` through `0xffffffff` for borrowed regions, and the recorded mapped suffix at compressed returns.

### Function does

- Checks the requested length, scratch capacity and OKM capacity in that order. It normalizes the PRK once, copies info once and uses the linked HMAC finish helper for each block. PRKs longer than 64 bytes and both digest phases use the same-profile SHA-256 routine.
- On success, writes the inner ByteList size at scratch byte 8 and copies info at scratch byte 128. For positive lengths, the inner ByteList after the final block contains K0 XOR ipad, the preceding digest when present, info, and the final counter byte. For length zero, the prepared size word and info are the only scratch writes.
- Copies a partial final block when necessary. At length 8160, it uses exactly 255 blocks and the last counter is 255.

### Function never

- Writes outside the documented scratch and OKM ranges and its private stack.
- Retains pointers or invokes the OS.
- Selects branches or memory addresses using secret bytes.

### Limits

| ISA | Scalar stack bytes | SHA-extension stack bytes |
|---|---:|---:|
| x86-64 | 864 | 496 |
| ARM64 | 832 | 544 |
| RV64GC | 928 | |

The stack bounds include nested calls and the x86-64 incoming return slot. It uses `ceil(length / 32)` HMAC finish calls with two SHA-256 calls each, and up to one additional SHA-256 call for PRK normalization.

### ABI

- Role: L2.
- Symbol: `crypto_hkdf_expand` (`_crypto_hkdf_expand` on macOS).
- Convention: the core ABI for each ISA under ARCHITECTURE.md §6, including on Windows.
- Argument order: `prk`, `info`, `length`, `scratch`, `okm`.

| ISA | Arguments | u64 result | Preserved |
|---|---|---|---|
| x86-64 | RDI, RSI, RDX, RCX, R8 | RAX | RBX, RBP, R12–R15, stack discipline, FS/GS base, MXCSR, MMX and DF |
| ARM64 | X0–X4 | X0 | X18–X29, LR, SP, V8–V15, FPCR, FPSR, TPIDR_EL0 |
| RV64GC | A0–A4 | A0 | S0–S11, RA, SP, GP, TP and modeled Sail system registers |

### Proofs

- [`equal`](../../lean/Proofs/HKDFSHA256/ExpandAllEqual.lean) checks the linked wrapper through its return on all 13 profiles, including scalar and SHA-accelerated ARM64 and x86-64 on Linux, Windows and macOS, and Linux RV64GC Sail. [Typed ARM64 and x86-64 statements](../../tests/runner/lean/ExpectedHKDFExpand.lean), [typed RV64 Sail statement](../../tests/runner/lean/ExpectedHKDFExpandRV.lean)
- Two admitted calls with equal public arguments have equal instruction and memory-address traces under independently permitted schedules. The proof checks status precedence, the encoded output and initialized scratch bytes, preservation outside the permitted writes, the ABI, the exact linked helper targets and the scheduler's exclusion from borrowed storage.
- The checker binds the same-profile HMAC key, HMAC finish and SHA-256 code, validates relocated images and runs native ABI guards and production vectors on five Linux profiles. It runs fresh trust-0 kernel checks, including a separate check of ARM64 FPCR preservation.

## Type `HkdfScratch`

The workspace for the inner hash inputs of `crypto_hkdf_expand`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `inner` | `ByteList` | The inner hash input, written by the function |
| 128 | `info` | bytes | The info bytes, then the byte i |

### Rules

- The buffer starts at a multiple of 8.
- `size` is at least 129 + `count` of `info`.

## Type `Length`

The number of output bytes.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `length` | u64 | Output bytes L of RFC 5869 |

### Rules

- 8 bytes, at a multiple of 8.

## Constant `CRYPTO_HKDF_LENGTH`

Status of `crypto_hkdf_expand` when `length` is above 8160.

## Constant `CRYPTO_HKDF_EXPAND_SCRATCH`

The scratch size of `crypto_hkdf_expand` is this plus the info bytes: 8 for `size`, 24 for the inner header, 64 for K0 ^ ipad, 32 for T(i - 1), 1 for i.

## Test vectors

- Wycheproof HKDF-SHA-256
  - File: [`hkdf_sha256_test.json`](https://github.com/C2SP/wycheproof/blob/65ca494727a52944c204441c860b039e6786b99b/testvectors_v1/hkdf_sha256_test.json), SHA-256 `bb2b462a38b251cb52a2aede706d6d4b62b26864f4e80c95497507ddb07c5f1e`.
  - The invalid cases are the lengths above 8160.
- Generated cases
  - Lengths 0, 1, 16, 31, 32, 33, 64, 100, 8160 and 8161, with info of 0, 1, 50 and 200 bytes.
  - Expected results: `cryptography` 50.0.2 (OpenSSL), pinned with hashes in [tests/generator/requirements.txt](../../tests/generator/requirements.txt).
- devp2p discv5 key derivation
  - File: [`discv5-wire-test-vectors.md`](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/discv5/discv5-wire-test-vectors.md), SHA-256 `dbcb81f70bc963cad2d5b28fd7ef99e0c4b4ce4d03497f7c75d63ef752115170`.
  - The initiator and recipient keys from the ECDH secret, the challenge data and the two node IDs.

## Proofs

- The Extract and Expand proofs cover all 13 linked profiles. [RISC-V model and caller assumptions](../models/riscv64.md)
- The verification registry records the source and profile scope. CI checks the external statement pin, axiom audit, fresh kernel replay, linked bytes and call targets. [Verification registry](../../lean/verification-scope.json)

## Results

<!-- CI generates the tick table for each function here. -->

### `crypto_hkdf_extract`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_hkdf_expand`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
