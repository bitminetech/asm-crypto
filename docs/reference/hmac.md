# HMAC-SHA-256

Message authentication codes.

## Contents

### Functions

- [`crypto_hmac_sha256`](#function-crypto_hmac_sha256): computes the HMAC-SHA-256 of a message.
- [`crypto_hmac_key`](#function-crypto_hmac_key): turns a key into the 64-byte K0.
- [`crypto_hmac_finish`](#function-crypto_hmac_finish): computes the inner and outer hashes.

### Types

- [`HmacScratch`](#type-hmacscratch): the workspace for the inner hash.
- [`Mac`](#type-mac): an HMAC-SHA-256 result.

### Constants

- [`CRYPTO_HMAC_SCRATCH`](#constant-crypto_hmac_scratch): the fixed part of the scratch size.

## Spec

- Document: [RFC 2104](https://www.rfc-editor.org/rfc/rfc2104), February 1997, with H = SHA-256 ([FIPS 180-4](https://doi.org/10.6028/NIST.FIPS.180-4)).
- Section: 2.
- Lean reference: [EthLib HMAC](../../lean/Imports/ethlib/EthLib/Cryptography/Hash/Hmac.lean) with [EthLib SHA-256](../../lean/Imports/ethlib/EthLib/Cryptography/Hash/Sha256.lean).
- The key rules follow [FIPS 198-1](https://doi.org/10.6028/NIST.FIPS.198-1) section 4: K0 is the key, or the hash of a key longer than 64 bytes, then zeros to 64 bytes.

## Function `crypto_hmac_sha256`

Computes H((K0 ^ opad) || H((K0 ^ ipad) || message)) with H = SHA-256.

### Signature

```
crypto_hmac_sha256(key, message, scratch, mac) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `key` | input | [`ByteList`](sha-256.md#type-bytelist), aligned to 8 bytes |
| `message` | input | [`ByteList`](sha-256.md#type-bytelist), aligned to 8 bytes |
| `scratch` | scratch | [`HmacScratch`](#type-hmacscratch), aligned to 8 bytes |
| `mac` | output | [`Mac`](#type-mac), 32 writable bytes aligned to 8 bytes |

### Returns

- `CRYPTO_OK` (unsigned 64-bit zero) when the scratch capacity is at least 96 plus the message count. The function writes the complete MAC.
- `CRYPTO_BUFFER_TOO_SMALL` (unsigned 64-bit one) for smaller admitted capacities. Every scratch and MAC byte retains its entry value.

### Caller must

- Supply two valid `ByteList` values. Each declared size must fit its independently accessible extent. Grant read access to both extents. Keep the key count below 2^61 and the message count below 2^61 − 64, so the 64-byte inner pad also fits the SHA-256 length limit.
- Set the first scratch word to the independently accessible capacity, at least 8 bytes. Grant read and write access to scratch and the stack frame, and write access to the MAC. Keep scratch, MAC and the writable stack mutually disjoint, and disjoint from both input extents and the linked code and constants. The two read-only inputs may overlap.
- Supply nonwrapping regions, the core ABI's stack alignment and the incoming return address. On x86-64 all accessed addresses and the return address must be canonical. The incoming return word must be readable and disjoint from scratch and MAC. Clear the direction flag before entry.
- Load the entry, both helpers and SHA-256 at the linked profile's recorded relative placement and alignment. Grant execute access to their instructions and read access to the SHA-256 image, including its literals. On RV64 allow the adjacent halfword fetched at compressed returns, keep all borrowed regions within `[0x80000000, 0x100000000)`, and use the scalar machine-mode Sail board with bare address translation and PMP disabled.
- Keep read-only borrowed bytes and any saved return slot stable until return. Keep exclusive use of the writable stack, scratch and MAC during the call.
- Use only public values to select buffer layouts and invocation timing. Prepare the key and message and handle secret scratch without revealing their bytes through caller branches, addresses, timing or other outputs.

### Function does

- Reads scratch capacity before normalizing the key or writing scratch or MAC.
- Normalizes the key with the linked `crypto_hmac_key`. Counts over 64 invoke the selected SHA-256 implementation once; shorter keys use copy and zero padding.
- Initializes the scratch prefix with a `ByteList` containing K0 XOR 0x36 followed by the message. The linked `crypto_hmac_finish` hashes it, then uses the same linked SHA-256 entry to hash K0 XOR 0x5c followed by the inner digest.
- Restores the calling stack and core ABI state. All caller-owned bytes outside the writable stack, initialized scratch prefix and MAC keep their entry values.

### Effects

- On success the scratch capacity word and tail beginning at byte 96 plus the message count keep their entry values. The initialized scratch prefix is secret.
- The status and complete MAC are the permitted outputs. Key and message bytes, old scratch and MAC payloads, and saved stack bytes do not select control flow, memory addresses or instruction count. The call makes no OS calls and retains no borrowed bytes after return.
- The code and return addresses, buffer addresses and accessible extents, stack placement, input size, offset and count fields, and scratch capacity are public.

### Limits

| ISA | Baseline stack bound | SHA extension stack bound |
|---|---:|---:|
| x86-64 | 832 bytes | 464 bytes |
| ARM64 | 800 bytes | 512 bytes |
| RISC-V | 896 bytes | |

- Bounds include nested SHA-256 and the x86-64 incoming return address. The return word is outside the writable stack.
- A successful call makes two SHA-256 calls plus one for counts over 64. A short-buffer call makes none.

### ABI

- Role L2. The symbol is `crypto_hmac_sha256` (`_crypto_hmac_sha256` on macOS). Windows x86-64 calls the System V AMD64 core through its wrapper.

| ISA | Key | Message | Scratch | MAC | Unsigned 64-bit status |
|---|---|---|---|---|---|
| x86-64 | `rdi` | `rsi` | `rdx` | `rcx` | `rax` |
| ARM64 | `x0` | `x1` | `x2` | `x3` | `x0` |
| RISC-V | `a0` | `a1` | `a2` | `a3` | `a0` |

### Reference

- [Pinned EthLib `Hmac.hmac32`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Hash/Hmac.lean) gives the successful output. The [Lean adapter](../../lean/Proofs/HMACSHA256/EntryReference.lean) also specifies the scratch result and both status values.

### Test vectors

- Each of five Linux profiles checks 6,150 direct ABI, guard, status, scratch and MAC cases using the [independent vector generator](../../tests/generator/hmac_entry_native_vectors.py). The production HMAC and HKDF entries run the pinned Wycheproof and generated vectors.

### Proofs

- [`equal`](../../lean/Proofs/HMACSHA256/EntryAllEqual.lean) covers the 13 linked profiles. Linux, Windows and macOS each have ARM64 scalar and FEAT_SHA256 and x86-64 scalar and SHA-NI variants. Linux also has the RV64GC scalar variant. [Typed ARM64 and x86-64 statements](../../tests/runner/lean/ExpectedHMACEntry.lean), [typed RV64 statements](../../tests/runner/lean/ExpectedHMACEntryRV.lean)
- Every successful schedule composes the actual same-profile key and finish helpers and their qualified SHA-256 calls. The contracts prove the returned MAC and literal statuses, preserved frames, paired decoded instruction and address traces with independent interfering schedules and ticks, and public retired instruction counts. ARM64 also preserves x18, full v8–v15, TLS, FPSR and arbitrary FPCR. The RV64 Sail contract preserves gp, tp and system registers. [RV64 board](../../lean/Models/RISCV64SailBoard.lean)
- CI checks the source closure, externally pinned typed statements, linked instruction and relocation identities, artifact and receipt mutations, native tests and fresh kernels for the entry and transitive helpers. [Verification scope](../../lean/verification-scope.json)

## Function `crypto_hmac_key`

Writes K0 for a key: the key bytes, or the SHA-256 of a key longer than 64 bytes, then zeros to 64 bytes.

### Signature

```
crypto_hmac_key(key, k0) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `key` | input | [`ByteList`](sha-256.md#type-bytelist), aligned to 8 bytes |
| `k0` | output | 64 bytes, aligned to 8 bytes |

### Returns

- `CRYPTO_OK` (unsigned 64-bit zero) for every valid call.

### Caller must

- Supply a valid `ByteList` at `key` with a count less than 2^61. Its declared size must fit the independently accessible extent. Grant read access to that entire extent.
- Grant write access to the entire 64-byte output at `k0` and read and write access to the stack frame below the incoming stack pointer.
- Keep the output and writable stack disjoint from one another, the accessible key extent, and linked code and constants. Load the helper and SHA-256 at the linked profile's recorded relative placement and alignment. Grant execute access to the helper and read and execute access to the linked SHA-256 image, including its literals.
- Supply the stack alignment, return address and runtime state required by the core ABI. On x86-64 the return slot at the incoming `rsp` must be canonical, readable, and disjoint from the output. The slot must hold a canonical return address and the direction flag must be clear.
- Keep the borrowed input bytes and the call's return address, code and constants stable until return.
- Keep exclusive ownership of the output and stack used by the call until return.
- Use only public values to choose the buffers, layout, and invocation timing. Prepare and use K0 without leaking its bytes through caller branches, addresses, timing, or disclosures.
- The key, output, stack, and code addresses and return address are public. The ByteList extent and its size, offset, and count words are public. The payload, incoming and outgoing output bytes, and stack bytes are secret.

### Function does

- Writes the key followed by zeros for counts from zero through 64, inclusive.
- For greater counts, hashes the payload with the profile's linked `crypto_sha256` and writes the digest followed by 32 zeros.
- Preserves the input, the core ABI's nonvolatile state and all bytes outside the output and writable stack.

### Function never

- Reads the previous output or uninitialized stack bytes.
- Reads outside the declared input, linked code and constants, saved return address, and initialized stack.
- Makes an OS call or retains access to any borrowed bytes after return.
- Selects a branch, call, or memory address based on key bytes. The public count selects the copy or hash path.

### Effects

- The caller receives the complete secret K0 block in `k0`. The status discloses completion.

### Limits

| ISA | Baseline stack bound | SHA extension stack bound |
|---|---:|---:|
| x86-64 | 576 bytes | 208 bytes |
| ARM64 | 512 bytes | 224 bytes |
| RISC-V | 592 bytes | |

- Stack bounds include the linked SHA-256 call and the x86-64 return address. The return address is outside the writable frame.
- For each profile the verified machine execution has a public instruction count and address trace. Counts up to 64 take the local copy and zero-fill path. Longer counts take the local call and zero-fill sequence plus the linked SHA-256 instruction trace.
- The Linux RV64 proof uses the [Sail board](../../lean/Models/RISCV64SailBoard.lean) in machine mode with bare translation and PMP disabled. The linked text, its accessible instruction-fetch suffix, and the granted data and stack fit in board RAM from `0x80000000` through `0xffffffff`.

### ABI

- Role: L0.
- Symbol: `crypto_hmac_key`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). Returns the status in the ABI integer return register.
- Argument order: `key`, `k0`.

| ISA | `key` | `k0` | Status | Return address |
|---|---|---|---|---|
| x86-64 | `rdi` | `rsi` | `rax` | `[rsp]` |
| ARM64 | `x0` | `x1` | `x0` | `x30` |
| RISC-V | `a0` | `a1` | `a0` | `ra` |

The core ABI register assignments are the same across Linux, Windows and macOS. The Windows x86-64 wrapper calls the System V AMD64 core convention.

| ISA | Preserved core state |
|---|---|
| x86-64 | `rbx`, `rbp`, `r12`–`r15`, the caller's stack pointer after return, and the clear direction flag |
| ARM64 | `x18`–`x29`, `x30`, `sp`, the preserved low halves of `v8`–`v15`, FPCR, FPSR, and TPIDR_EL0 |
| RISC-V | `sp`, `gp`, `tp`, `s0`–`s11`, all floating-point registers, FCSR, and the [modeled system registers](../../lean/Proofs/HMACSHA256/RISCV64KeyEqual.lean) |

### Reference

- [`EthLib.Cryptography.Hash.Hmac.blockKey` at `784bccaf`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Hash/Hmac.lean)
- [`Crypto.Reference.hmacKey`](../../lean/Reference/HMACSHA256.lean) adapts the reference to the fixed-size output.

### Test vectors

- The direct ABI probe covers 6,150 independently generated cases per Linux profile, with counts 0 through 1,024 and six payload offsets. The [generator](../../tests/generator/hmac_key_native_vectors.py) derives expected blocks from RFC 2104 and Python's SHA-256.
- The linked HMAC and HKDF callers also run the Wycheproof and generated vectors listed below.

### Proofs

- The independently pinned `equal` claim covers the baseline and SHA-extension x86-64 and ARM64 images on Linux, Windows, and macOS, and the baseline Sail RV64 image on Linux. Each long-key case uses the SHA-256 callee from the same linked image. The check binds both images and freshly replays the SHA-256 profile claims against their independent typed statement alongside the HMAC key claims. The proof covers the literal return status, all output bytes, the ABI and memory frame, and equal instruction and address traces under independent permitted schedules. [Expected Lean statement](../../tests/runner/lean/ExpectedHMACKey.lean) · [Proof entry points](../../lean/Proofs/HMACSHA256/KeyAllEqual.lean)

## Function `crypto_hmac_finish`

Hashes the supplied inner bytes, then hashes K0 ^ opad followed by the inner digest into the MAC.

### Signature

```
crypto_hmac_finish(inner, k0, mac) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `inner` | input | [`ByteList`](sha-256.md#type-bytelist), aligned to 8 bytes |
| `k0` | input | 64-byte normalized key block, aligned to 8 bytes |
| `mac` | output | 32-byte [`Mac`](#type-mac), aligned to 8 bytes |

### Returns

- `CRYPTO_OK` (unsigned 64-bit zero) for every valid call.

### Caller must

- Supply a valid `ByteList` whose declared size fits its independently accessible extent and whose count is less than 2^61. Grant read access to the entire extent and the 64 bytes at `k0`.
- Grant write access to all 32 MAC bytes and read and write access to the stack frame below the incoming stack pointer.
- Keep the output and writable stack disjoint from one another, both input extents, and linked code and constants.
- Load the helper and SHA-256 at their linked placement and alignment. Grant execute access to the helper and read and execute access to the SHA-256 image and its literals.
- Supply the core ABI's stack alignment and return address. On x86-64 the incoming return slot must be canonical, readable, and disjoint from the output. Its address value must be canonical and the direction flag must be clear.
- Keep the shared inputs, code, constants and return address stable until return. Keep exclusive ownership of the output and the writable frame until return.
- Use public data to choose the buffers, layout and invocation timing. The addresses, return address and `ByteList` size, offset, count and accessible extent are public. K0, the inner payload, incoming and outgoing MAC bytes and stack bytes are secret. Prepare and consume the secret data without leaking it through branches, addresses, timing or disclosures.

### Function does

- Hashes exactly the payload specified by the inner list's offset and count using the profile's linked `crypto_sha256`.
- Builds a 120-byte stack `ByteList` containing a 24-byte header, K0 XOR 0x5c and the 32-byte inner digest. The same SHA-256 entry hashes its 96-byte payload into `mac`.
- Preserves both inputs, the core ABI's nonvolatile state and all bytes outside `mac` and the writable stack.

### Function never

- Reads old MAC bytes or uninitialized stack bytes.
- Accesses memory outside the declared grants, makes OS calls, or retains borrowed bytes past return.
- Selects branches, call targets or addresses from K0, payload bytes, old MAC bytes or stack contents.

### Effects

- The caller receives the complete 32-byte MAC and the successful return status.

### Limits

| ISA | Baseline stack bound | SHA extension stack bound |
|---|---:|---:|
| x86-64 | 704 bytes | 336 bytes |
| ARM64 | 640 bytes | 352 bytes |
| RISC-V | 720 bytes | |

- Stack bounds include the deeper SHA-256 call and the x86-64 incoming return address. The return address is outside the writable frame.

### ABI

- Role: L0.
- Symbol: `crypto_hmac_finish`, local to its object.
- Convention: the core ABI for each ISA. The Windows x86-64 wrapper calls the System V AMD64 core.
- Argument order: `inner`, `k0`, `mac`.

| ISA | `inner` | `k0` | `mac` | Status |
|---|---|---|---|---|
| x86-64 | `rdi` | `rsi` | `rdx` | `rax` |
| ARM64 | `x0` | `x1` | `x2` | `x0` |
| RISC-V | `a0` | `a1` | `a2` | `a0` |

### Reference

- The [pinned EthLib HMAC implementation](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Hash/Hmac.lean) defines the inner and outer hash expressions. [`Crypto.Reference.hmacFinish`](../../lean/Reference/HMACSHA256.lean) takes the supplied inner payload and K0 block as inputs to those expressions.

### Test vectors

- The [direct vector generator](../../tests/generator/hmac_finish_native_vectors.py) computes the two SHA-256 hashes independently using Python. Each of five Linux profiles runs 6,150 cases, covering inner counts from zero through 1,024 at six offsets. The runner also checks the status, preserved ABI state, guard bytes and full stack bound.
- The production HMAC and HKDF entries also execute this helper under their Wycheproof and generated vector sets.

### Proofs

- [`equal`](../../lean/Proofs/HMACSHA256/FinishAllEqual.lean) covers the ARM64 and x86-64 baseline and SHA-extension implementations on Linux, Windows and macOS, and the RV64GC implementation on Linux. Each linked helper invokes the same profile's qualified SHA-256 twice. [Typed ARM64 and x86-64 contracts](../../tests/runner/lean/ExpectedHMACFinish.lean), [typed RV64 contract](../../tests/runner/lean/ExpectedHMACFinishRV.lean)
- The contracts cover the decoded instruction and effective-address traces with independent schedule events, public instruction counts, entire MAC, literal zero status, preserved ABI state, and write bounds. The ARM64 contract preserves arbitrary FPCR, x18 and the full v8–v15 registers. The RV64 Sail execution uses valid RAM on the machine-mode board with bare translation and PMP disabled. [RV64 board](../../lean/Models/RISCV64SailBoard.lean)
- CI reports a checked result after the pinned typed contracts and source closure, exact linked artifacts, same-profile SHA-256, mutation gates, fresh kernels and Linux native tests all match. [Verification scope](../../lean/verification-scope.json)

## Type `HmacScratch`

The workspace for the inner hash input.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `inner` | `ByteList` | The inner hash input, written by the function |

### Rules

- The buffer starts at a multiple of 8.
- `crypto_hmac_sha256` needs `size` of at least 96 + `count` of `message`.

## Type `Mac`

An HMAC-SHA-256 result.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `mac` | 32 bytes | The outer SHA-256 digest |

### Rules

- 32 bytes.
- The buffer starts at a multiple of 8.

## Constant `CRYPTO_HMAC_SCRATCH`

The scratch size of `crypto_hmac_sha256` is this plus the message bytes: 8 for `size`, 24 for the inner header, 64 for K0 ^ ipad.

## Test vectors

- Wycheproof HMAC-SHA-256, the valid cases
  - File: [`hmac_sha256_test.json`](https://github.com/C2SP/wycheproof/blob/65ca494727a52944c204441c860b039e6786b99b/testvectors_v1/hmac_sha256_test.json), SHA-256 `2d201cfa61d1bf95e6f5d07d96634b4a348b31e8eaa277ad7c8d09677b7a743f`.
  - Expected results: the reference below, which must give a MAC that starts with each Wycheproof tag.
- Generated keys and messages
  - Keys of 0, 1, 31, 32, 33, 63, 64, 65, 100, 131 and 200 bytes, with messages of 0 to 1000 bytes.
  - Expected results: `cryptography` 50.0.2 (OpenSSL), pinned with hashes in [tests/generator/requirements.txt](../../tests/generator/requirements.txt).

## Proofs

- The Lean `equal` statements cover `crypto_hmac_sha256`, `crypto_hmac_key`, and `crypto_hmac_finish` in the recorded Linux runners. They apply the shared stateless baseline and reuse the SHA-256 proof at each linked call. The three targets use the ARM64 AAPCS64, x86-64 System V AMD64, and RV64GC LP64D conventions. [Stateless baseline](../../lean/Proofs/StatelessBaseline.lean)
- The Linux RV64 claims use Sail execution of the linked HMAC and SHA-256 code for safety and modeled timing. [RISC-V model and caller assumptions](../models/riscv64.md)

| ISA | Lean statements and theorems |
|---|---|
| ARM64 | [ARM64Equal.lean](../../lean/Proofs/HMACSHA256/ARM64Equal.lean) |
| x86-64 | [X86Equal.lean](../../lean/Proofs/HMACSHA256/X86Equal.lean) |

- The caller supplies valid, aligned byte ranges backed by independently established extents. Code is loaded at the recorded relative addresses and stays read-only during the call. The caller reserves the stack and owns the writable buffers throughout the call. The environment may advance between instructions if it preserves the active borrows and satisfies the target's scheduling assumptions. The proofs assume that the checked models and loader profiles match the target environment.

- The total stack reservations for the entry, key helper and finishing helper are 800, 512 and 640 bytes on ARM64 and 896, 592 and 720 bytes on RV64. On x86-64 they are 832, 576 and 704 bytes, including the incoming return slot. The Lean statements bound modeled steps as functions of the public input lengths. The timing proof uses profiles whose step costs obey the stated public observation law. Physical timing depends on the target satisfying that law.

- CI requires the external statement and source pin, fresh kernel replay, the axiom audit, matching linked Linux executables and passing Linux vectors before reporting a checked result in the heatmap. [Registered scope and artifact checks](../../lean/verification-scope.json)

## Results

<!-- CI generates the tick table for each function here. -->

### `crypto_hmac_sha256`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_hmac_key`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_hmac_finish`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
