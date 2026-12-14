# AES-128

Block cipher.

## Contents

### Functions

- [`crypto_aes128_expand`](#function-crypto_aes128_expand): expands a key into the round keys.
- [`crypto_aes128_encrypt4`](#function-crypto_aes128_encrypt4): encrypts 4 blocks.
- [`crypto_aes128_bitslice`](#function-crypto_aes128_bitslice): turns 64 bytes into bit planes, or back.
- [`crypto_aes128_sbox`](#function-crypto_aes128_sbox): SubBytes on bit planes.
- [`crypto_aes128_mix`](#function-crypto_aes128_mix): ShiftRows, MixColumns and AddRoundKey on bit planes.

### Types

- [`Aes128Key`](#type-aes128key): a 16-byte key.
- [`Planes`](#type-planes): 64 bytes as 8 bit planes.
- [`Schedule`](#type-schedule): the 11 round keys as planes.

## Spec

- Document: [FIPS 197](https://doi.org/10.6028/NIST.FIPS.197-upd1), updated May 2023.
- Section: 5.1 (Cipher), 5.2 (KeyExpansion), with Nk = 4 and Nr = 10.

## Function `crypto_aes128_expand`

Expands a 16-byte AES-128 key into the eleven round keys used by Encrypt4.

### Signature

```
crypto_aes128_expand(key, schedule) -> u64
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `key` | input | `Aes128Key` |
| `schedule` | output | `Schedule` |

### Caller must

- Supply an 8-byte-aligned, readable 16-byte key and an 8-byte-aligned, readable and writable 704-byte schedule. Keep them disjoint and separate from the writable scratch stack. The output may be uninitialized.
- Use the core ABI stack alignment and return linkage. Provide exclusive scratch through all callees, and on x86-64 a readable return word at the incoming stack pointer. Keep the return target outside the expansion body and meet the ISA's address and alignment rules.
- Provide the checked executable AES image and readable literals at their linked addresses. Relative to the linked CTR entry, expansion starts at `0x4e0` on x86-64, `0x3f0` on ARM64, and `0x600` on RV64. Grant execution over the full checked instruction fetch ranges, including the RV64 suffix bytes. The ARM64 fetch model maps the bound image and literal bytes RX. Keep schedule and scratch writes disjoint from the borrowed image and literals.
- On RV64, deploy on the pinned Sail scalar board in machine mode with bare translation and PMP disabled. Place the loaded image, literals, buffers, stack and return target in board RAM at `0x80000000..0xffffffff`. The linked literal table has address 2 modulo 8 and the direction words at offsets 14 and 22 are 8-byte-aligned.
- Prepare the secret key before invocation. Treat the invocation timing, entry point, argument addresses, lengths, stack and return linkage as public. Keep the result schedule and residual secrets in the caller's stack and call-clobbered registers within the caller's disclosure policy.

### Function does

- Computes w[0] through w[43] of FIPS 197 section 5.2. The optimized SubWord path calls the linked Bitslice and S-box routines.
- Writes eleven consecutive 64-byte round slots. Each slot encodes four identical copies of its round key across eight bit planes, filling all 64 lane positions.
- Returns status zero at the first return to the caller. Preserves the core ABI state under the applicable model.

### Function never

- Writes outside the 704-byte output and scratch stack. Leaves the input key unchanged.
- Uses key bytes to select a branch, operand address or instruction count within the modeled execution.
- Makes an OS call.

### Limits

- Maximum stack borrow including callees is 664 bytes on x86-64 including the 8-byte incoming return slot, 624 bytes on ARM64, and 672 bytes on RV64.
- Certified instruction bounds through the first return are 346521 on x86-64, 62835 on ARM64, and 277810 on RV64.

### ABI

- Role: L0.
- Symbol: `crypto_aes128_expand`, local to its object.
- Convention: core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `key`, `schedule`. The arguments are buffer pointers.
- Return: zero in the u64 status register. The final forward Bitslice call sets this register, and the expansion loop latch and epilogue preserve it.

### Reference

[`aes128Expand`](../../lean/Reference/AES128CTR.lean) instantiates `EthLib.Cryptography.Aes.keyExpansion 4 10` from Ethereum EthLib commit `784bccaf1632af158cbe8fd7c056137cfd6c47b8`.

### Proofs

- [typed statement for `equal`](../../tests/runner/lean/ExpectedAES128Expand.lean)
- [ISA-specific `equal` statements and artifact profiles](#equal-proof-profiles)

The proof pairs complete first-return executions even when secret keys and output contents differ. The instruction timing claim assumes cost is determined by public architectural observations. The loader provides the checked image without writable physical aliases. The scheduler respects the call's borrowed regions throughout execution. ARM64 replay preserves arbitrary FPCR, and RV64 replay executes the pinned Sail steps and preserves the modeled system state. Test vectors exercise the direct ABI with FIPS 197 Appendix A.1 and independent schedules, and the linked CTR and GCM callers with their established production vectors.

## Function `crypto_aes128_encrypt4`

Encrypts 4 blocks of 16 bytes with the Cipher of FIPS 197 section 5.1, in place.

### Signature

```
crypto_aes128_encrypt4(schedule, blocks) -> u64
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `schedule` | input | `Schedule` |
| `blocks` | state | 64 bytes |

### Caller must

- Supply a readable 704-byte `schedule` with eleven round keys. Each 64-byte group of planes must decode to four copies of its round key. The eleven keys may be arbitrary.
- Supply 64 readable and writable bytes at `blocks`. Align both pointers to 8 bytes and keep both regions disjoint from one another, the code and the stack.
- Reserve the stack space below and supply a valid return address. Keep the code immutable and grant exclusive use of the data and stack for the call.
- On RV64, place code and data inside the scalar Sail board RAM range `[0x80000000, 0x100000000)`. The proof assumes machine mode, bare translation and disabled PMP. Mapping a Linux deployment to that board remains a deployment assumption.

### Function does

- Encrypts the four consecutive 16-byte blocks independently in place. After the initial key addition, it runs nine full rounds and a final round without MixColumns.
- Returns zero on the first return. The last conversion from planes to bytes supplies that value.

### Function never

- Writes outside the 64-byte buffer and its writable stack space.
- Chooses a branch or a memory address using secret block or key bytes. The trace comparison fixes public placement, pointers and return context.
- Makes an OS call.

### Limits

| ISA | Stack including nested calls | Instruction bound | Entry relative to CTR |
|---|---:|---:|---:|
| ARM64 | 384 bytes | 15,860 | `0x5f0` |
| RISC-V 64 | 432 bytes | 67,485 | `0x910` |
| x86-64 | 424 bytes | 83,959 | `0x750` |

### ABI

- Role: L0.
- Symbol: `crypto_aes128_encrypt4`, local to its object.
- The core ABI in ARCHITECTURE.md section 6 passes `schedule` first and `blocks` second. The result is in `x0`, `a0` or `rax`.
- ARM64 and RV64 require 16-byte stack alignment and a link aligned to four or two bytes respectively. ARM64 preserves FPCR.
- On x86-64 the incoming stack pointer is 8 modulo 16. The 424 bytes comprise 416 writable bytes below the stack pointer and the readable 8-byte canonical return address. Return advances the stack pointer by 8.

### Reference

Each output block equals [EthLib AES `cipher 10`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Aes/Block.lean) applied to the supplied schedule and that block's original bytes.

### Proofs

- The [typed statement for `equal`](../../tests/runner/lean/ExpectedAES128Encrypt4.lean) specifies all three ISAs. See the [profile table](#equal-proof-profiles).
- The linked-image check covers all 13 profiles, including nested and incoming call targets and the RV64 fetch suffix `01 00`. The five Linux profiles also exercise two NIST cases, 770 independent four-block cases and the production AES and GCM vectors.

## Function `crypto_aes128_bitslice`

Converts four 16-byte AES blocks to eight bit planes, or converts eight planes back to four blocks. The function updates its buffer in place.

### Signature

```
crypto_aes128_bitslice(blocks, direction) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `blocks` | state | 64-byte buffer holding four AES blocks or `Planes` |
| `direction` | input | 8-byte buffer holding a little-endian unsigned 64-bit direction |

### Returns

- `0` as an unsigned 64-bit status after replacing the buffer.

### Caller must

- Align both buffers to 8 bytes. Grant reading and writing of the 64-byte state buffer and reading of the 8-byte direction buffer. Keep the buffers disjoint from each other and from the writable stack.
- Initialize direction to zero for blocks to planes or to a nonzero value for planes to blocks. Keep the direction value stable through return.
- Supply the core ABI's stack alignment and a valid public return address outside the function body. On x86-64, the return word at entry RSP must be readable and canonical. ARM64 supplies a 4-byte-aligned LR and RISC-V supplies a 2-byte-aligned RA.
- Keep writable memory disjoint from the linked AES instruction and literal image. Preserve the placement and bytes checked for the profile. Grant the ISA's required instruction fetches, including the two-byte suffix at the end of each mapped RISC-V routine.
- Prepare secret data in the state buffer before invocation. Keep the invocation time, entry, buffer addresses and sizes, direction value, stack, and return linkage public. Decide whether to disclose the transformed buffer after return. The status is public.

### Function does

- Forward transposes the bit positions within each 8-byte word, then transposes the byte positions across the eight words. Inverse performs these two transposes in reverse order.
- Preserves the AES block values under the corresponding layout interpretation across all four blocks.
- Restores the core ABI's nonvolatile registers and returns to the supplied link.

### Function never

- Uses state-buffer contents to choose a branch, address, or instruction count.
- Writes outside the 64-byte state buffer and the writable callee stack.
- Writes the direction cell or return link, calls the OS, or leaves pending accesses.

### Limits

- Stack including return linkage is 40 bytes on x86-64, zero bytes on ARM64, and 16 bytes on RISC-V. The x86-64 writable part is 32 bytes.

### ABI

- Role: L0.
- Symbol: `crypto_aes128_bitslice`, local to its object.
- Convention: the core ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `blocks`, `direction`.

### Reference

The [Lean permutation](../../lean/Reference/AES128Bitslice.lean) defines both directions.
The [block interpretation proof](../../lean/Proofs/AES128CTR/BitsliceEthLib.lean) uses the pinned [EthLib AES block](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Aes/Block.lean).

### Tests

The [direct generator](../../tests/generator/aes128_bitslice.py) checks FIPS 197 intermediate states and independent basis, mixed-lane, and public direction cases. The linked caller tests run production AES-CTR and GCM against known-answer, CAVP, Wycheproof, and independent vectors.

### Proofs

The `equal` statements specify execution through the return to the caller, zero status, the ABI frame, the in-place conversion, and paired architectural observations for matching public calls. Both conditional branches stay within the checked routine. The last instruction is its only return.
The timing claim assumes an instruction-cost model determined by public observations. The loader supplies the checked image at the specified placement without writable physical aliases.
The RISC-V model uses the pinned scalar Sail board in machine mode with bare translation and PMP disabled. The mapped routines and fetch suffixes and the borrowed bytes are in the board's RAM from `0x80000000` through `0xffffffff`.
[typed statement for `equal`](../../tests/runner/lean/ExpectedAES128Bitslice.lean)

## Function `crypto_aes128_sbox`

Applies SubBytes to all 64 bytes in `Planes`, in place.

### Signature

```
crypto_aes128_sbox(planes) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `planes` | state | `Planes` |

### Returns

- `0` as an unsigned 64-bit status after replacing the state.

### Caller must

- Supply a readable and writable 64-byte `Planes` buffer aligned to 8 bytes.
- Grant read and write access to the buffer and the writable stack, and keep both disjoint from the loaded AES image. Keep the image's instruction bytes readable and executable as required by the target, including the two-byte RISC-V fetch suffix at the end of each mapped routine.
- Supply the core ABI's stack alignment and valid return linkage. On x86-64 the return word at entry RSP must be readable and contain a canonical address. ARM64 and RISC-V supply a four-byte-aligned LR and a two-byte-aligned RA respectively.
- Prepare the secret planes in the existing buffer before invoking the substitution. Invocation timing, the entry and buffer addresses, the fixed extent, the stack and the return linkage are public.
- Keep the input and substituted lanes secret. The function writes the result only to the borrowed buffer, and the caller decides whether to disclose it after return. The zero status is public.

### Function does

- Applies the FIPS 197 section 5.1.1 substitution independently to each byte. Byte `0x00` maps to `0x63`.
- Computes the inverse in GF(2⁸) with polynomial x⁸ + x⁴ + x³ + x + 1, then applies the affine map with constant `0x63`.
- Preserves the core ABI's nonvolatile registers and returns to the caller with its stack restored.

### Function never

- Uses secret-dependent branches, memory addresses or instruction counts.
- Reads beyond the declared buffer, linked instructions and call stack.
- Writes beyond the buffer and the writable callee stack.
- Calls the OS or leaves pending accesses.

### Limits

- Stack including return linkage is at most 360 bytes on x86-64, 288 bytes on ARM64 and 320 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_aes128_sbox`, local to its object.
- Convention: the core ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `planes`.

### Reference

- The [Lean adapter](../../lean/Reference/AES128Sbox.lean) uses [EthLib's `sbox`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Aes/Block.lean) for every lane.
- The lane numbering and bit order are those of [`Planes`](#type-planes).

### Test vectors

- The direct ABI probe runs all FIPS 197 Table 4 substitutions in every lane plus mixed-lane vectors independently calculated by polynomial multiplication and inversion. [Generator](../../tests/generator/aes128_sbox.py)
- Production CTR and GCM tests exercise key expansion and encryption through the linked callers. They include AES known-answer, CAVP, Wycheproof and independently generated cases.

### Proofs

The checked `equal` claim covers the linked first return, zero status, stack and ABI frame,
the substitution on all 64 lanes, the memory access footprint and paired schedules with
identical public observations. The linked caller establishes stack and buffer ownership. The
loader preserves the checked instruction bytes and their placement, with no writable physical
alias. The timing claim assumes an instruction-cost model determined by public observations.
The RISC-V execution uses the pinned scalar Sail board in machine mode with bare translation
and PMP disabled. The entire loaded code, return fetch suffix and borrowed memory are in the
board's RAM from `0x80000000` through `0xffffffff`. The claim covers all thirteen linked OS,
ISA and SHA build profiles.
[typed statement for `equal`](../../tests/runner/lean/ExpectedAES128Sbox.lean)

## Function `crypto_aes128_mix`

Applies ShiftRows, optional MixColumns, and AddRoundKey in place to four AES blocks held in eight 64-bit bit planes.

### Signature

```
crypto_aes128_mix(planes, round_key, columns) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `planes` | state | Pointer to 64 readable and writable bytes in `Planes` format |
| `round_key` | input | Pointer to 64 readable bytes holding one round key from a `Schedule` |
| `columns` | input | Pointer to a readable little-endian u64. Zero skips MixColumns. Every nonzero value applies it. |

### Caller must

- Pass all three buffer pointers aligned to eight bytes. Keep the writable planes and stack ranges disjoint from each other and from the shared key, selector, return link and image bytes.
- Keep the linked AES routine image and literals in the placement used to resolve their linked addresses. Grant execution on the image and read access to the referenced literals and return slot. Supply an aligned, valid return link outside this routine. On RISC-V, place the image, return target and borrowed ranges in the pinned Sail scalar RAM mapping from `0x80000000` through `0xffffffff`, including the bytes needed for instruction fetch past compressed instruction boundaries.
- Publish when a call occurs, its buffer and stack addresses, return location and selector. Prepare the data and key under the caller's secret-data rules and disclose the resulting planes only when the caller authorizes that disclosure. A caller sharing the result buffer with a concurrent observer must wait until the call returns.

### Function does

- Apply EthLib ShiftRows in each of the four blocks, apply EthLib MixColumns when the selector is nonzero, and XOR the bitsliced round key.
- Return a u64 status of zero.

### Function never

- Write outside the planes and its private stack.
- Make an OS call.
- Use the key or input plane values to select instructions or memory addresses. The paired first-return traces compare calls with the same public placement and selector under the modeled instruction costs.

### Limits

| ISA | Stack bytes | Step bound |
|---|---:|---:|
| x86-64 | 80 including the return address | 509 |
| ARM64 | 64 | 359 |
| RISC-V | 112 | 532 |

### ABI

- Role: L0.
- Symbol: `crypto_aes128_mix`, local to its object.
- Convention: core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `planes`, `round_key`, `columns`.
- Return: zero in the u64 status register.

### Reference

[`aes128Mix`](../../lean/Reference/AES128Mix.lean) composes ShiftRows, optional MixColumns, and AddRoundKey from Ethereum EthLib at commit `784bccaf1632af158cbe8fd7c056137cfd6c47b8`.

### Proofs

- [typed statement for `equal`](../../tests/runner/lean/ExpectedAES128Mix.lean)
- [`equal` statements for `crypto_aes128_mix`](#equal-proof-profiles)

## Type `Aes128Key`

A 16-byte AES-128 key.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `key` | 16 bytes | The key bytes in FIPS 197 order |

### Rules

- The buffer starts at a multiple of 8.

## Type `Planes`

4 blocks of 16 bytes as 8 bit planes.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 8i | `plane[i]` | u64 | Bit i of every byte: byte g = 16 * block + k at bit g |

### Rules

- 64 bytes, at a multiple of 8.
- k = r + 4c is the FIPS 197 state byte of row r and column c.

## Type `Schedule`

The 11 round keys of FIPS 197 section 5.2, each repeated 4 times, as `Planes`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 64r | `round[r]` | `Planes` | Round key r, for r from 0 to 10 |

### Rules

- 704 bytes, at a multiple of 8. `CRYPTO_AES128_SCHEDULE_SIZE` in [include/aes.inc](../../include/aes.inc).
- It holds key material. It lives on the stack of the calling function.

## Test vectors

- NIST CAVP AES known answers: `ECBGFSbox128.rsp`, `ECBKeySbox128.rsp`, `ECBVarKey128.rsp` and `ECBVarTxt128.rsp`, encrypt cases
  - File: [`KAT_AES.zip`](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/aes/KAT_AES.zip), SHA-256 `a203b16c9246b2ebae31dee5de21a606be80cf78ceabaca37150236fa098eb60`.
  - Run through `crypto_aes128_ctr` with the plaintext as the counter block and 16 zero bytes as input, so the output is the ciphertext.
- The CTR and GCM vectors in [ctr.md](ctr.md) and [gcm.md](gcm.md).

## Equal proof profiles

Each linked statement applies the stateless `equal` baseline to one core routine. The ARM64 and x86-64 profiles cover Linux, Windows, and macOS with the corresponding artifact checks. Sail models the Linux RV64 executions. [Baseline definition](../../lean/Proofs/StatelessBaseline.lean)

| Routine | x86-64 System V AMD64 | ARM64 AAPCS64 | Linux RV64GC LP64D |
|---|---|---|---|
| `crypto_aes128_expand` | [Statement](../../lean/Proofs/AES128CTR/X86ExpandEqual.lean) | [Statement](../../lean/Proofs/AES128CTR/ARM64ExpandEqual.lean) | [Statement](../../lean/Proofs/AES128CTR/RISCV64ExpandEqual.lean) |
| `crypto_aes128_encrypt4` | [Statement](../../lean/Proofs/AES128CTR/X86EncryptEqual.lean) | [Statement](../../lean/Proofs/AES128CTR/ARM64EncryptEqual.lean) | [Statement](../../lean/Proofs/AES128CTR/RISCV64EncryptEqual.lean) |
| `crypto_aes128_bitslice` | [Statement](../../lean/Proofs/AES128CTR/X86BitsliceEqual.lean) | [Statement](../../lean/Proofs/AES128CTR/ARM64BitsliceEqual.lean) | [Statement](../../lean/Proofs/AES128CTR/RISCV64BitsliceEqual.lean) |
| `crypto_aes128_sbox` | [Statement](../../lean/Proofs/AES128CTR/X86SboxBaseline.lean) | [Statement](../../lean/Proofs/AES128CTR/ARM64SboxBaseline.lean) | [Statement](../../lean/Proofs/AES128CTR/RISCV64SboxBaseline.lean) |
| `crypto_aes128_mix` | [Statement](../../lean/Proofs/AES128CTR/X86MixBaseline.lean) | [Statement](../../lean/Proofs/AES128CTR/ARM64MixBaseline.lean) | [Statement](../../lean/Proofs/AES128CTR/RISCV64MixBaseline.lean) |

- The caller establishes the buffer extents, separation, alignment, return state, ABI, and exclusive stack and writable regions. The proved stack bounds including callees for expansion are 664 bytes on x86-64, 624 on ARM64, and 672 on RV64. The corresponding `encrypt4` bounds are 424, 384, and 432 bytes. The x86-64 bounds include the return slot.
- The loader maps the linked code and constants at the checked offsets without writable aliases. The scheduler respects the borrow scope throughout the call. The routines finish synchronously and make no OS calls.
- Hardware is assumed to implement the pinned instruction models. On ARM64, preservation of FPCR and any SME state outside the imported model is an assumption of the scalar profile. [ARM64 model](../models/arm64.md)
- Addresses, selector arguments, and the return target are public. Keys, schedules, block contents, and planes are secret. The designated output or updated state is the only payload result. The caller protects stack temporaries and call-clobbered registers and applies the disclosure policy during preparation, invocation, and use of outputs. The timing models require that each executed instruction's cost depends only on its public architectural observation.
- CI checks the external statement pin, allowed axioms, fresh kernel replay, and linked instruction bytes and constants before updating the generated result cells. [Verification scope](../../lean/verification-scope.json)

## Results

<!-- CI generates the tick table for each function here. -->

### `crypto_aes128_expand`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_aes128_encrypt4`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_aes128_bitslice`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_aes128_sbox`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_aes128_mix`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
