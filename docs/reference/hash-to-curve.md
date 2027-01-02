# Hash to curve

Hashes a message to a point of G2.

## Contents

### Functions

- [`crypto_bls_expand_message_xmd`](#function-crypto_bls_expand_message_xmd): expands a message into uniform bytes with SHA-256.
- [`crypto_bls_hash_to_g2`](#function-crypto_bls_hash_to_g2): hashes a message to a point of G2.
- [`crypto_bls_xmd`](#function-crypto_bls_xmd): computes expand_message_xmd without checks.
- [`crypto_bls_fp_from_bytes64`](#function-crypto_bls_fp_from_bytes64): reads 64 big-endian bytes as an element of Fp.
- [`crypto_bls_fp2_sgn0`](#function-crypto_bls_fp2_sgn0): writes sgn0 of an element of Fp2.
- [`crypto_bls_simple_swu`](#function-crypto_bls_simple_swu): maps an element of Fp2 to E2'.
- [`crypto_bls_swu_g`](#function-crypto_bls_swu_g): computes the curve function of E2'.
- [`crypto_bls_iso_map_g2`](#function-crypto_bls_iso_map_g2): maps a point of E2' to E2.
- [`crypto_bls_psi`](#function-crypto_bls_psi): computes the endomorphism psi of E2.
- [`crypto_bls_psi2`](#function-crypto_bls_psi2): computes psi applied twice.
- [`crypto_bls_g2_mul_neg_x`](#function-crypto_bls_g2_mul_neg_x): multiplies a point of E2 by the BLS parameter.
- [`crypto_bls_clear_cofactor`](#function-crypto_bls_clear_cofactor): clears the cofactor of a point of E2.
- [`crypto_bls_hash_to_g2_point`](#function-crypto_bls_hash_to_g2_point): hashes a message to a point of G2.

### Types

- [`G2Affine`](#type-g2affine): the affine coordinates of a point of E2.
- [`H2cScratch`](#type-h2cscratch): the workspace of the hash.

### Constants

- [`CRYPTO_BLS_H2C_SCRATCH`](#constant-crypto_bls_h2c_scratch): the fixed part of an `H2cScratch`.
- [`CRYPTO_BLS_XMD_LENGTH`](#constant-crypto_bls_xmd_length): the length is above 8160.
- [`CRYPTO_BLS_POINT_AT_INFINITY`](#constant-crypto_bls_point_at_infinity): the point has no affine form.

## Spec

- Document: [cryptography-specs v0.3.0](https://github.com/ethereum/cryptography-specs/blob/bb6dfe55198243682bc2eaf94611af2dbce1be6f/EthLib/Cryptography/Bls/HashToCurve.lean), commit `bb6dfe55198243682bc2eaf94611af2dbce1be6f`.
- Section: `EthLib/Cryptography/Bls/HashToCurve.lean`, and `Exports/Bls.lean` (`expandMessageXmdExport`, `hashToG2Export`).
- It follows [RFC 9380](https://www.rfc-editor.org/rfc/rfc9380), the suite `BLS12381G2_XMD:SHA-256_SSWU_RO_`: `expand_message_xmd` (section 5.3.1, with section 5.3.3 for a DST above 255 bytes), `hash_to_field` with count 2 and L = 64 (section 5.2), the simplified SWU map (section 6.6.2) onto the curve E2' with A' = 240 u, B' = 1012 (1 + u) and Z = -(2 + u), the 3-isogeny of appendix E.3, and the cofactor clearing of appendix G.3.
- SHA-256 is `crypto_sha256` ([sha-256.md](sha-256.md)).

## Function `crypto_bls_expand_message_xmd`

Expands a message and a DST into `length` uniform bytes (`expandMessageXmd`).

### Signature

```
crypto_bls_expand_message_xmd(message, dst, length, scratch, uniform) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `dst` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `length` | input | [`Length`](hkdf.md#type-length) |
| `scratch` | scratch | `H2cScratch` |
| `uniform` | output | [`ByteList`](sha-256.md#type-bytelist) |

### Returns

- `CRYPTO_OK`: `uniform` holds `length` bytes.
- `CRYPTO_BLS_XMD_LENGTH`: `length` is above 8160. Nothing is written.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_BLS_H2C_SCRATCH` + `count` of `message` + `count` of `dst` bytes, or `uniform` fewer than 24 + `length` bytes. Nothing is written.

### Caller must

- Pass valid `ByteList` values in `message` and `dst`. They are not checked.
- Set the `size` field of `scratch` and of `uniform` to their buffer sizes.
- Keep `scratch` and `uniform` apart from each other and from the inputs.

The SHA-256 length limit applies only if the requested length and both capacities pass the checks. Each SHA-256 input must be shorter than 2^61 bytes. This requires 17 + the DST count and 67 + the message count + the length of DST' to be below 2^61.

### Function does

- Checks `length`, then `scratch`, then `uniform`. A scratch requirement above the u64 range always fails the capacity check.
- Replaces a DST above 255 bytes with SHA-256("H2C-OVERSIZE-DST-" || DST).
- Computes b_0 = H(Z_pad || message || I2OSP(length, 2) || 0 || DST'), b_1 = H(b_0 || 1 || DST') and b_i = H((b_0 xor b_(i-1)) || i || DST'), with DST' = DST || I2OSP(len(DST), 1).
- Sets `offset` of `uniform` to 24 and `count` to `length`, and writes the first `length` bytes of b_1 || b_2 || ...
- Keeps the `size` field of `uniform`.

### Function never

- Reads more than the `ByteList` headers, their `count` bytes, `length` and the `size` fields.
- Writes more than `scratch`, `uniform` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Proofs

- **equal** — The [expected statement](../../tests/runner/lean/ExpectedBlsExpandMessageXmdStandard.lean) checks the output against [EthLib expansion](../../lean/Reference/BlsXmd.lean), length and capacity checks, unchanged buffers on failure, ABI restoration and the instruction bound for each [profile](../../lean/verification-scope.json).

### Limits

- Stack: 656 bytes on x86-64 (return address included), 608 bytes on ARM64, 704 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `crypto_bls_expand_message_xmd` (`_crypto_bls_expand_message_xmd` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `message`, `dst`, `length`, `scratch`, `uniform`.

### Reference

The [Lean reference](../../lean/Reference/BlsXmd.lean) uses [EthLib expandMessageXmd](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/HashToCurve.lean#L97). The [workspace bounds](../../lean/Proofs/BlsXmd/Layout.lean) account for the SHA-256 input header and the complete preimage of each hash.

## Function `crypto_bls_hash_to_g2`

Hashes a message to a point of G2 and writes its affine coordinates (`hashToG2`, `hashToG2Export`).

### Signature

```
crypto_bls_hash_to_g2(message, dst, scratch, point) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `dst` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `scratch` | scratch | `H2cScratch` |
| `point` | output | `G2Affine` |

### Returns

- `CRYPTO_OK`: `point` holds the coordinates.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_BLS_H2C_SCRATCH` + `count` of `message` + `count` of `dst` bytes. Nothing is written.
- `CRYPTO_BLS_POINT_AT_INFINITY`: the point has no affine coordinates. The output is unchanged.
- `CRYPTO_INVALID_ENCODING` from the hash-to-point worker leaves the output unchanged.

### Caller must

- Pass valid `ByteList` values in `message` and `dst`. Both byte strings and their lengths are public. Keep the DST length plus 17 below 2^61 bytes. The message length plus 67 and the tagged DST length must also total less than 2^61 bytes. The tagged DST includes its length byte and uses a 32-byte digest for DSTs longer than 255 bytes.
- Set the `size` field of `scratch` to its buffer size.
- Keep `scratch` and `point` apart from each other and from the inputs.

### Function does

- Checks `scratch` first.
- Takes u0 and u1 from `hash_to_field` with 256 bytes of `crypto_bls_expand_message_xmd`.
- Maps each with the simplified SWU map and the 3-isogeny, adds the two points in the former affine workspace, and clears the cofactor. The fifth cofactor temporary reuses 288 bytes of completed XMD scratch.
- Writes x.c0, x.c1, y.c0 and y.c1 of the affine point.

### Function never

- Reads more than the `ByteList` headers, their `count` bytes and the `size` field of `scratch`.
- Writes more than `scratch`, `point` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Reserve 4096 bytes plus both input lengths for scratch to rule out `CRYPTO_BUFFER_TOO_SMALL`.
- Including callees, reserve 3072 stack bytes on x86-64 (including the return address), 3296 on ARM64 and 3392 on RISC-V.

### Proofs

- **equal** checks the [expected statement](../../tests/runner/lean/ExpectedBlsHashToG2Standard.lean) against the [pinned EthLib export](../../lean/Reference/BlsHashToG2.lean). Success publishes 192 bytes. Every failure preserves the output. Insufficient capacity also preserves scratch.
- The caller provides aligned byte lists, a valid scratch size header, shared inputs and exclusive output, stack and scratch. Concurrent calls must respect those borrows. The loader provides the checked instructions, constants and target features. RISC-V uses the [scalar Sail board](../../lean/Models/RISCV64SailBoard.lean) and two executable bytes after the return.
- The [instruction bounds](../../lean/verification-scope.json) include the point worker with 256 XMD output bytes, affine conversion and all four field encodings.

### ABI

- Role: L2.
- Symbol: `crypto_bls_hash_to_g2` (`_crypto_bls_hash_to_g2` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `message`, `dst`, `scratch`, `point`.

## Function `crypto_bls_xmd`

Writes the first `length` bytes of `expand_message_xmd` (`expandMessageXmd`), without the checks of `crypto_bls_expand_message_xmd`.

### Signature

```
crypto_bls_xmd(message, dst, length, work, uniform) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `dst` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `length` | input | [`Length`](hkdf.md#type-length) |
| `work` | scratch | An 8-byte size followed by work bytes |
| `uniform` | output | [`ByteList`](sha-256.md#type-bytelist) |

### Returns

- `CRYPTO_OK` on every valid invocation.

### Caller must

- Pass valid `ByteList` inputs. Each SHA-256 input must be shorter than 2^61 bytes. This requires 17 + the DST count and 67 + the message count + the length of DST' to be below 2^61.

- Pass `length` at most 8160.
- Pass `work` of at least 368 + max(323 + `count` of `message`, 17 + `count` of `dst`) bytes, at a multiple of 8.
- Provide at least 24 + `length` bytes for `uniform`. Set the size fields of `work` and `uniform` to their independently established extents.
- Keep `work` and `uniform` apart from each other and from the inputs.

### Function does

- Takes DST = SHA-256("H2C-OVERSIZE-DST-" || DST) for a DST above 255 bytes, and DST' = DST || I2OSP(len(DST), 1).
- Computes b_0 = H(Z_pad || message || I2OSP(length, 2) || 0 || DST'), b_1 = H(b_0 || 1 || DST') and b_i = H((b_0 xor b_(i-1)) || i || DST'), with `crypto_sha256`.
- Preserves the output size, writes offset 24 and count `length`, and copies the first `length` bytes of b_1 || b_2 || ... into the part.

### Function never

- Reads more than the `ByteList` headers, their `count` bytes and `length`.
- Writes more than `work`, `uniform` and its own stack.
- Makes an OS call.

### Proofs

- **equal** — The [expected statement](../../tests/runner/lean/ExpectedBlsXmdStandard.lean) checks the output against [EthLib expansion](../../lean/Reference/BlsXmd.lean), SHA-256 calls, ABI restoration and the instruction bound for each [profile](../../lean/verification-scope.json).

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V. Including SHA-256, the bounds are 592, 512 and 592 bytes respectively.

### ABI

- Role: L0.
- Symbol: `crypto_bls_xmd`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `message`, `dst`, `length`, `work`, `uniform`.

### Reference

The [Lean reference](../../lean/Reference/BlsXmd.lean) uses [EthLib expandMessageXmd](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/HashToCurve.lean#L97). The [workspace bounds](../../lean/Proofs/BlsXmd/Layout.lean) account for the SHA-256 input header and the complete preimage of each hash.

## Function `crypto_bls_fp_from_bytes64`

Reads a 64-byte big-endian integer and writes its canonical Montgomery representation modulo the BLS12-381 base-field prime.

### Signature

```
crypto_bls_fp_from_bytes64(bytes, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | 64 bytes containing a big-endian integer |
| `result` | output | [`FpElement`](bls12-381.md#type-fpelement) |

### Caller must

- Lend 64 readable input bytes and a disjoint writable 48-byte result aligned to eight bytes. Every 64-byte string is accepted. RV64 loads the input byte by byte, x86-64 uses word loads, and ARM64 uses paired word loads from normal memory.
- On x86-64, also lend read access to the incoming return slot and the result. The field addition reads back words it has just written. The initial contents of the result can be arbitrary on every profile.
- Lend disjoint readable and writable stack space as specified under Limits. Follow the selected ABI for stack and return alignment. The loader supplies the linked code and the read-only, eight-byte-aligned Montgomery and modulus constants.

### Function does

- Splits the input into low 384 bits and high 128 bits. It calls `crypto_bls_fp_mul_standard` twice with canonical Montgomery constants, then calls `crypto_bls_fp_add_standard` to write the canonical result and return `CRYPTO_OK` (0).

### Function never

- Writes outside `result` and its borrowed stack.
- Makes an OS call.

### Confidentiality

All 64 input bytes are secret. The result releases the canonical Montgomery encoding of their residue modulo the base-field prime. Argument addresses, stack placement, linked image placement and return linkage are public. The caller manages input preparation, invocation timing and release of the result under its own confidentiality policy.

### Reference

- The Lean reference uses EthLib `HashToCurve.fpFromBytesL` at commit `784bccaf1632af158cbe8fd7c056137cfd6c47b8`. [Lean reference](../../lean/Reference/BlsFpFromBytes64.lean)

### Proofs

- The caller-state `equal` statements cover the exact linked wrapper and both field operations. They prove the result, zero status, borrow safety, ABI preservation and equal architectural instruction and address traces across secret inputs. RV64 includes scheduled Sail retirement. [ARM64](../../lean/Proofs/BlsFpFromBytes64/ARMEqual.lean), [x86-64 baseline](../../lean/Proofs/BlsFpFromBytes64/X86Equal.lean), [x86-64 accelerated](../../lean/Proofs/BlsFpFromBytes64/X86ADXEqual.lean), [RV64](../../lean/Proofs/BlsFpFromBytes64/RISCVEqual.lean), [typed statements](../../tests/runner/lean/ExpectedBlsFpFromBytes64.lean)

### Limits

- Inclusive stack below entry, including linked callees, is 264 bytes on x86-64, 272 bytes on ARM64, and 336 bytes on RV64. The incoming x86-64 return slot adds eight readable bytes.
- Inclusive retired instruction bounds are 1,328 on x86-64 baseline, 884 on x86-64 accelerated, 1,001 on ARM64, and 2,018 on RV64.

### ABI

- Role: L0.
- Symbol: `crypto_bls_fp_from_bytes64`, local to its object.
- The selected core ABI passes `bytes` first and `result` second. Status uses the ABI integer return register.

## Function `crypto_bls_fp2_sgn0`

Writes the RFC 9380 `sgn0Fp2` bit. The result is 1 when the first coefficient is odd or when the first coefficient is zero and the second coefficient is odd.

### Signature

```
crypto_bls_fp2_sgn0(a, bit) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | [`Fp2Element`](bls12-381.md#type-fp2element) |
| `bit` | output | [`Valid`](secp256k1.md#type-valid) |

### Caller must

- Supply two canonical Montgomery residues in the readable 96-byte Fp2 input.
- Lend a disjoint writable eight-byte output word. Align the input and output to eight bytes.
- Lend a disjoint stack with the target ABI alignment and readable and writable space below the entry pointer. The incoming x86-64 return slot must be readable.
- Use the ABI of the selected target. The loader supplies the linked code and read-only field constants at the verified addresses.

### Function does

- Normalizes both coefficients with `crypto_bls_fp_canonical`, then writes the RFC 9380 sign to `bit` and returns `CRYPTO_OK` (0) in the ABI integer return register.

### Function never

- Writes outside `bit` and the borrowed stack.
- Makes an OS call.

### Confidentiality

Both coefficients are secret. The result releases one RFC 9380 sign bit. Argument addresses, stack placement and return linkage are public. The caller must arrange preparation, invocation timing and use of the returned bit under its own confidentiality policy.

### Reference

- Decodes the Montgomery coefficients and applies EthLib `Fp2.sgn0` at commit `784bccaf1632af158cbe8fd7c056137cfd6c47b8`. [Lean reference](../../lean/Reference/BlsFp2Sgn0.lean), [RFC 9380 §4.1](https://www.rfc-editor.org/rfc/rfc9380.html#section-4.1)

### Proofs

- `equal` proves the result, borrow safety, ABI preservation and equality of architectural instruction and address traces across secret inputs on all 13 linked profiles. Each proof starts at the caller state and covers both calls to `crypto_bls_fp_canonical` and the linked multiplication they use. RV64 includes scheduled Sail retirement. [ARM64](../../lean/Proofs/BlsFp2Sgn0/ARMEqual.lean), [x86-64 baseline](../../lean/Proofs/BlsFp2Sgn0/X86Equal.lean), [x86-64 accelerated](../../lean/Proofs/BlsFp2Sgn0/X86ADXEqual.lean), [RV64](../../lean/Proofs/BlsFp2Sgn0/RISCVEqual.lean), [typed statements](../../tests/runner/lean/ExpectedBlsFp2Sgn0.lean)

### Limits

- Inclusive stack below entry, including both levels of linked callees, is 280 bytes on x86-64, 320 bytes on ARM64, and 400 bytes on RV64. The incoming x86-64 return slot adds 8 readable bytes.
- Inclusive retired instruction bounds are 1,316 on x86-64 baseline, 872 on x86-64 accelerated, 1,001 on ARM64, and 1,791 on RV64.

### ABI

- Role: L0.
- Symbol: `crypto_bls_fp2_sgn0`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns an integer status.
- Argument order: `a`, `bit`.

## Function `crypto_bls_simple_swu`

Maps u to a point (x, y) of E2' by the steps of `simpleSwu` (RFC 9380 section 6.6.2).

### Signature

```
crypto_bls_simple_swu(xy, u) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `xy` | output | [`G2Xy`](bls12-381.md#type-g2xy) |
| `u` | input | [`Fp2Element`](bls12-381.md#type-fp2element) |

### Returns

- `CRYPTO_OK`: `xy` holds the point.
- `CRYPTO_INVALID_ENCODING`: neither g(x1) nor g(x2) is a square, which RFC 9380 rules out. Nothing is written.

### Caller must

- Keep `xy` apart from `u`.

### Function does

- With d = Z^2 u^4 + Z u^2: x1 = B' / (Z A') when d is 0, else x1 = (-B' / A') (1 + 1 / d).
- Takes x1 and y = sqrt(g(x1)) when g(x1) is a square, else x2 = Z u^2 x1 and y = sqrt(g(x2)), with `crypto_bls_swu_g` and `crypto_bls_fp2_sqrt`.
- Negates y when sgn0(u) differs from sgn0(y).

### Function never

- Writes more than `xy` and its own stack.
- Makes an OS call.

### Proofs

- **equal** — The [expected statement](../../tests/runner/lean/ExpectedBlsSimpleSwuStandard.lean) checks the [EthLib reference](../../lean/Reference/BlsSimpleSwu.lean), output preservation on failure, registers, and the instruction bound for each [profile](../../lean/verification-scope.json).
- The caller supplies a public canonical Montgomery input and disjoint aligned storage. The denominator, root selection and sign branches depend on that public input. The loader supplies the checked code and literals. Concurrent users must respect the shared input and exclusive stack and output borrows.
- Including nested calls, reserve 2368 bytes on x86-64 (including the return address), 2432 on ARM64 and 2544 on RISC-V.

### Limits

- Stack of its own: 944 bytes on x86-64 (return address included), 976 bytes on ARM64, 992 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_bls_simple_swu`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `xy`, `u`.

## Function `crypto_bls_swu_g`

Computes g(x) = x^3 + A' x + B' on E2'.

### Signature

```
crypto_bls_swu_g(x, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `x` | input | [`Fp2Element`](bls12-381.md#type-fp2element) |
| `result` | output | [`Fp2Element`](bls12-381.md#type-fp2element) |

### Status

- Returns zero for every reduced field input.

### Caller must

- Lend a readable 96-byte `x` with two canonical Montgomery coefficients in real, imaginary order. Each coefficient occupies 48 little-endian bytes.
- Lend a disjoint, exclusively readable and writable 96-byte `result` in the same layout. Both pointers are 8-byte aligned.
- Provide the aligned core stack and return linkage. Keep inputs, code and the linked field and curve constants stable throughout the call. Keep the stack and output separate from one another and from these shared regions.

### Function does

- Evaluates the curve polynomial at a candidate x-coordinate from step 4 of [EthLib simpleSwu](../../lean/Imports/ethlib/EthLib/Cryptography/Bls/HashToCurve.lean). The coefficients are A′ = (0, 240) and B′ = (1012, 1012).
- Stores the canonical result using three Fp2 multiplications and two Fp2 additions, then returns `CRYPTO_OK`.

### Function never

- Writes outside `result` and the borrowed stack.
- Uses the prior result contents or uninitialised stack bytes to compute the answer.
- Calls the OS or selects instructions or addresses based on the field values.

### Effects

- The caller retains both buffers. The helper retains no pointers and may leave intermediate field values on its stack. The caller controls release of the result and any subsequent clearing.

### Limits

- The wrapper uses 256 bytes on x86-64 including the incoming return address, 288 bytes on ARM64 and 304 bytes on RISC-V.
- The complete call needs 1416 bytes below the entry stack pointer on x86-64 plus the readable eight-byte return address, 1456 bytes on ARM64 or 1552 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_bls_swu_g`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `x`, `result`. The status is returned by value.
- Called twice by `crypto_bls_simple_swu`. Calls `crypto_bls_fp2_mul` and `crypto_bls_fp2_add`.

### Timing and confidentiality

- Input and output coefficients are secret. Buffer addresses, code and table placement, stack placement and return linkage are public. For equal public inputs the architectural instruction and address traces match.

### Proofs

- [`equal` expected statements](../../tests/runner/lean/ExpectedBlsSwuG.lean) cover [ARM64](../../lean/Proofs/BlsSwuG/ARMAmbient.lean), [x86-64 and ADX](../../lean/Proofs/BlsSwuG/X86Ambient.lean) and [RV64 with Sail](../../lean/Proofs/BlsSwuG/RISCVAmbient.lean). They bind the [EthLib polynomial](../../lean/Reference/BlsSwuG.lean), result, status, ABI, memory ownership, return and trace guarantees to the linked code.

## Function `crypto_bls_iso_map_g2`

Maps a point of E2' to E2 with the 3-isogeny of RFC 9380 appendix E.3 (`isoMapG2`).

### Signature

```
crypto_bls_iso_map_g2(xy, point) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `xy` | input | [`G2Xy`](bls12-381.md#type-g2xy) |
| `point` | output | [`G2Point`](bls12-381.md#type-g2point) |

### Returns

- Returns zero for every reduced input pair.

### Caller must

- Supply two reduced Fp2 values as the 192-byte input. Keep the exclusive 288-byte `point` output apart from `xy`. Both buffers are aligned to eight bytes.

### Function does

- Computes x_num = k13 x^3 + k12 x^2 + k11 x + k10, x_den = x^2 + k21 x + k20, y_num = k33 x^3 + k32 x^2 + k31 x + k30 and y_den = x^3 + k42 x^2 + k41 x + k40.
- Writes (x_num / x_den, y y_num / y_den, 1), or the point at infinity when a denominator is 0.
- Inverts the product of the denominators once. Multiplying that product by its inverse gives Z. Adding 1 − Z to both coordinates yields (1, 1, 0) at a pole, since EthLib defines the inverse of zero as zero.

### Function never

- Writes more than `point` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 544 bytes on x86-64 (return address included), 576 bytes on ARM64, 592 bytes on RISC-V. With callees, reserve 1712, 1744 and 1840 bytes respectively.

### ABI

- Role: L0.
- Symbol: `crypto_bls_iso_map_g2`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns zero.
- Argument order: `xy`, `point`.

### Reference

The [Lean reference](../../lean/Reference/BlsIsoMapG2.lean) calls the pinned EthLib `HashToCurve.isoMapG2`. The [field proof](../../lean/Proofs/BlsIsoMapG2/Plan.lean) covers both zero denominators and proves the table identity k41 = 3 k20.

### Proofs

The [equal declarations](../../lean/Proofs/BlsIsoMapG2Equal.lean) and [expected statements](../../tests/runner/lean/ExpectedBlsIsoMapG2.lean) cover ARM64, RISC-V and both x86-64 profiles. The caller reserves the aligned stack and protects inputs, results and temporary bytes. The operation schedule is fixed for a given profile. The [image checker](../../tests/runner/check_bls_iso_map_g2_linked_images.py) checks both hash-to-G2 sites, all 35 calls, their callees and the coefficient table on seven targets. The loader must preserve these linked instructions, call displacements, data and fetch windows.

## Function `crypto_bls_psi`

- Role: L0. Local G2 helper.

Applies the G2 endomorphism defined by EthLib and described in RFC 9380 appendix G.3.

### Signature

```
crypto_bls_psi(point, result) -> status
```

| Name | Role | Type |
|---|---|---|
| `point` | Shared input | 8-byte-aligned pointer to a 288-byte [G2Point](bls12-381.md#type-g2point) |
| `result` | Exclusive output | 8-byte-aligned pointer to a 288-byte G2Point |
| `status` | Return value | `u64` with value zero (`CRYPTO_OK`) |

### Caller must

- Grant read access to the complete input and initialize all six canonical Montgomery coefficients. Arbitrary canonical Jacobian coordinates are accepted, including nonzero X or Y at infinity. Curve membership is unnecessary.
- Grant write access over the whole output. Keep the output and scratch disjoint from each other and from the shared input, linked code, constants, and incoming x86-64 return slot. Grant execution for the complete linked call tree and read access to its constants and the incoming x86-64 return slot. Keep the shared bytes stable throughout the call and allow concurrent accesses only as permitted by the corresponding borrow.
- Establish the indicated core ABI with a valid public return continuation. Reserve the stack extent in the table and grant it read and write access. Keep the input and output addresses, stack address, linked placement, return continuation, and selected public CPU profile fixed when comparing observations.
- Use a CPU that implements the linked profile. The accelerated x86-64 profile requires BMI2 and ADX for the nested field multiplications.
- On RV64, use the [scalar Sail board](../../lean/Models/RISCV64SailBoard.lean) in machine mode with bare translation and PMP disabled. Place all borrowed input, output, stack, constants, code and fetch suffix bytes in the RAM window `[0x80000000, 0x100000000)`. Supply the two executable fetch bytes following each linked instruction image.
- Keep the environment schedule and timing assumptions independent of secrets. The fixed instruction and address trace supports a timing claim on deployments whose instruction and memory timings do not depend on hidden operand values for that trace. The caller controls invocation timing and any disclosure of the resulting coordinates. The initial coefficients, infinity predicate, and prior output and scratch contents may be secret.

### Function does

- Writes `(c1 * conjugate(x), c2 * conjugate(y), 1)` from the affine coordinates of a finite point. At infinity it copies all 288 input bytes.
- Calls the linked G2 affine conversion and performs two Fp negations and two Fp2 multiplications. Selects the final coordinates without branching on the infinity predicate.
- Returns zero through the core ABI continuation and preserves the nonvolatile registers. The ARM64 proof includes X18, the modeled SIMD state and arbitrary FPCR. The RV64 proof includes GP, TP, and the modeled system registers.
- Writes the disjoint `t2` scratch point supplied by its `crypto_bls_clear_cofactor` caller.

### Function never

- Reads the prior result or writes outside its output and stack borrows.
- Branches on a coordinate or uses one to form a memory address.
- Makes an OS call.

### ABI and limits

`crypto_bls_psi` is an object-local L0 symbol.

| ISA and core ABI | Point | Result | Status | Stack and return | Maximum stack extent |
|---|---|---|---|---|---|
| System V AMD64 | RDI | RSI | RAX | RSP is 8 mod 16 at entry. The return consumes the incoming 8-byte return slot. | 1872 bytes including the slot |
| AAPCS64 | X0 | X1 | X0 | SP is 16-byte aligned and restored. Control returns to the incoming X30. | 1936 bytes |
| RV64GC LP64D | A0 | A1 | A0 | SP is 16-byte aligned and restored. Control returns to the incoming RA. | 2048 bytes |

The instruction bounds through return are 240,189 on ARM64, 522,151 on RV64, 515,691 on baseline x86-64 and 511,029 on accelerated x86-64.

### Reference and proof

The [Lean reference](../../lean/Reference/BlsPsi.lean) applies `EthLib.Cryptography.Bls.HashToCurve.psi` at EthLib commit `784bccaf1632af158cbe8fd7c056137cfd6c47b8` to the decoded canonical Montgomery point. The [typed equal claims](../../tests/runner/lean/ExpectedBlsPsiStandard.lean) pin the input, output, status, frame, steps, and complete paired trace on all 13 linked profiles.

## Function `crypto_bls_psi2`

- Role: L0. Local G2 helper.

Applies the square of the G2 endomorphism defined by EthLib and described in RFC 9380 appendix G.3.

### Signature

```
crypto_bls_psi2(point) -> status
```

| Name | Role | Type |
|---|---|---|
| `point` | Exclusive in-place state | 8-byte-aligned pointer to a 288-byte [G2Point](bls12-381.md#type-g2point) |
| `status` | Return value | `u64` with value zero (`CRYPTO_OK`) |

### Caller must

- Grant read and write access to the complete point and initialize all six canonical Montgomery coefficients. Arbitrary canonical Jacobian coordinates are accepted, including nonzero X or Y at infinity. Curve membership is unnecessary.
- Keep the point and scratch borrows disjoint from one another and from the borrowed code, constants, and any incoming return slot. Grant execution over the linked code of the complete call tree and read access over all constants and the incoming x86-64 return slot. Keep those shared bytes stable and allow concurrent accesses only as permitted by the corresponding shared or exclusive borrow.
- Establish the indicated core ABI with a valid public return continuation. Reserve the stack extent in the table and grant it read and write access. Keep stack and point addresses, linked placement, return continuation, and the selected public CPU profile fixed when comparing observations.
- Use a CPU that implements the selected linked profile. The accelerated x86-64 profile requires BMI2 and ADX for the nested field multiplications.
- On RV64, use the [scalar Sail board](../../lean/Models/RISCV64SailBoard.lean) in machine mode with bare translation and PMP disabled. Place all borrowed point, stack, constants, and code bytes in the RAM window `[0x80000000, 0x100000000)`. Supply the two executable fetch bytes following each linked instruction image.
- Keep the environment schedule and timing assumptions independent of secrets. The fixed instruction and address trace supports a timing claim on deployments whose instruction and memory timings do not depend on hidden operand values for that trace. The caller controls invocation timing and any disclosure of the resulting coordinates. The six initial coefficients, the infinity predicate, and prior scratch contents may be secret.

### Function does

- Replaces a finite point with `(c1Psi2 * x, -y, 1)` using its affine coordinates. Preserves all 288 bytes of the original point at infinity.
- Calls the linked G2 affine conversion, Fp2-by-Fp multiplication, and Fp2 negation. Uses the Z bytes as temporary storage after consuming the original coordinates, then selects the final coordinates without branching on the infinity predicate.
- Returns zero through the core ABI continuation and preserves the nonvolatile registers. The ARM64 proof includes X18, the modeled SIMD state and arbitrary FPCR. The RV64 proof includes GP, TP, and the modeled system registers.
- Uses the exclusive borrow of the `t3` scratch point supplied by its `crypto_bls_clear_cofactor` caller.

### Function never

- Writes outside the point and its stack borrow.
- Branches on a coordinate or uses one to form a memory address.
- Makes an OS call.

### ABI and limits

`crypto_bls_psi2` is an object-local L0 symbol.

| ISA and core ABI | Point | Status | Stack and return | Maximum stack extent |
|---|---|---|---|---|
| System V AMD64 | RDI | RAX | RSP is 8 mod 16 at entry. The return consumes the incoming 8-byte return slot. | 1776 bytes including the slot |
| AAPCS64 | X0 | X0 | SP is 16-byte aligned and restored. Control returns to the incoming X30. | 1840 bytes |
| RV64GC LP64D | A0 | A0 | SP is 16-byte aligned and restored. Control returns to the incoming RA. | 1952 bytes |

The instruction bounds through return are 238,660 on ARM64, 517,356 on RV64, 512,321 on baseline x86-64 and 508,547 on accelerated x86-64.

### Reference and proof

The [Lean reference](../../lean/Reference/BlsPsi2.lean) applies `EthLib.Cryptography.Bls.HashToCurve.psi2` at EthLib commit `784bccaf1632af158cbe8fd7c056137cfd6c47b8` to the decoded canonical Montgomery point. The [typed equal claims](../../tests/runner/lean/ExpectedBlsPsi2Standard.lean) pin the in-place result, status, frame, steps, and complete paired trace on all 13 linked profiles.

## Function `crypto_bls_g2_mul_neg_x`

Computes both signs of the BLS parameter multiple. The signed result corresponds to EthLib’s `HashToCurve.mulNegX`.

### Signature

```
crypto_bls_g2_mul_neg_x(point, positive, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `point` | input | [`G2Point`](bls12-381.md#type-g2point) |
| `positive` | output | [`G2Point`](bls12-381.md#type-g2point) |
| `result` | output | [`G2Point`](bls12-381.md#type-g2point) |

### Returns

- `CRYPTO_OK` on every permitted input.

### Caller must

- Provide one readable canonical point and two readable and writable outputs. All three buffers are disjoint, each 288 bytes and aligned to 8 bytes. Keep the exclusive stack separate from the buffers and the loaded images.
- The loader provides the bound code, the 32-byte little-endian scalar and the aligned field constants. The scalar and field constants remain readable and unchanged for the call.

### Function does

- Calls `crypto_bls_g2_mul` with the fixed scalar `0xd201000000010000` to store the positive multiple in `positive`. Calls `crypto_bls_g2_neg` on that point to store the signed multiple in `result`.
- For an on-curve input, the two outputs are projectively equal to EthLib’s `G1.mulNat point blsX` and `HashToCurve.mulNegX point`, respectively.

### Function never

- Writes more than `positive`, `result` and its own stack.
- Makes an OS call.

### Proofs

- The [expected `equal` statement](../../tests/runner/lean/ExpectedBlsG2MulNegXStandard.lean) covers all seven targets and thirteen linked profiles. See the [ARM64](../../lean/Proofs/BlsG2MulNegX/ARMEqual.lean), [x86-64 and ADX](../../lean/Proofs/BlsG2MulNegX/X86Equal.lean) and [RISC-V Sail](../../lean/Proofs/BlsG2MulNegX/RISCVEqual.lean) proofs.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including callees, the stack bounds are 2688 bytes on x86-64, 2816 bytes on ARM64 and 2864 bytes on RISC-V.
- The modeled instruction bounds are 15,326,996 on baseline x86-64, 11,051,498 on accelerated x86-64, 10,108,995 on ARM64 and 23,271,364 on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_bls_g2_mul_neg_x`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `point`, `positive`, `result`.

## Function `crypto_bls_clear_cofactor`

Clears the cofactor of a point of E2 by the steps of RFC 9380 appendix G.3 (`clearCofactor`).

### Signature

```
crypto_bls_clear_cofactor(point, work, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `point` | input | [`G2Point`](bls12-381.md#type-g2point) |
| `work` | scratch | 1440 bytes for five 288-byte points |
| `result` | output | [`G2Point`](bls12-381.md#type-g2point) |

### Returns

- `CRYPTO_OK` for every permitted input.

### Caller must

- Supply a readable point with canonical coordinates and readable and writable scratch and result buffers. All three ranges are disjoint and aligned to eight bytes. Provide a separate exclusive stack for the full call.
- Keep the linked code and literal data loaded at the bound addresses. Maintain the declared read and write permissions throughout all twelve calls. Treat coordinates, results and scratch contents as secret. Buffer addresses, code layout and stack positions are public.

### Function does

- Retains −t1 in the result buffer while forming t1 = x P, t2 = psi(P), t3 = psi2(2 P) and t5 = t3 - t2.
- Reuses t3 for t1 + t2. Computes t4 = x t3 using the old t1 slot for the positive multiple, then t2 = t5 + t4 and t3 = t2 + (−t1) with the retained point.
- Writes t3 - P to the result. Each addition writes to a separate point.
- For every on-curve input, including infinity, the result is projectively equal to EthLib’s `HashToCurve.clearCofactor`. The [reference](../../lean/Reference/BlsClearCofactor.lean) specifies the exact result coordinates for all permitted inputs.

### Function never

- Writes more than `result` and `work` and its own stack.
- Makes an OS call.

### Proofs

- The [expected `equal` statement](../../tests/runner/lean/ExpectedBlsClearCofactorStandard.lean) covers all seven targets and thirteen linked profiles. See the [ARM64](../../lean/Proofs/BlsClearCofactor/ARMEqual.lean), [x86-64 and ADX](../../lean/Proofs/BlsClearCofactor/X86Equal.lean) and [RISC-V Sail](../../lean/Proofs/BlsClearCofactor/RISCVEqual.lean) proofs.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including callees, the stack bounds are 2752 bytes on x86-64, 2912 bytes on ARM64 and 2976 bytes on RISC-V.
- The modeled instruction bounds are 31,926,519 on baseline x86-64, 23,298,045 on accelerated x86-64, 20,855,353 on ARM64 and 47,950,781 on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_bls_clear_cofactor`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `point`, `work`, `result`.

## Function `crypto_bls_hash_to_g2_point`

Hashes a message to a point of G2 (`hashToG2`), without the checks of `crypto_bls_hash_to_g2`.

### Signature

```
crypto_bls_hash_to_g2_point(message, dst, work, point) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `dst` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `work` | scratch | The `work` part of an `H2cScratch` |
| `point` | output | [`G2Point`](bls12-381.md#type-g2point) |

### Returns

- `CRYPTO_OK`: `point` holds the point.
- `CRYPTO_INVALID_ENCODING`: from `crypto_bls_simple_swu`.

### Caller must

- Pass `work` of at least `CRYPTO_BLS_H2C_SCRATCH` - 8 + `count` of `message` + `count` of `dst` bytes.
- Keep `work` and `point` apart from each other and from the inputs.

### Function does

- Initializes a length of 256 at work offset 0, a 280-byte output at offset 8 and a scratch buffer of 696 + message count + DST count bytes at offset 1704. The first field element reuses that scratch after XMD returns.
- Takes 256 bytes from `crypto_bls_xmd`, and u0 and u1 from them with `crypto_bls_fp_from_bytes64` (`hash_to_field`).
- Maps u0 and u1 with `crypto_bls_simple_swu` and `crypto_bls_iso_map_g2`, adds the two points in the former affine workspace, and clears the cofactor. The fifth cofactor temporary reuses 288 bytes of completed XMD scratch.

### Function never

- Reads more than the `ByteList` headers and their `count` bytes.
- Writes more than `work`, `point` and its own stack.
- Makes an OS call.

### Proofs

- **equal** — The [expected statement](../../tests/runner/lean/ExpectedBlsHashToG2PointStandard.lean) checks the status and Jacobian result against [EthLib](../../lean/Reference/BlsHashToG2Point.lean) by projective equality. On failure the point bytes are unchanged.
- The caller supplies public message and DST bytes, aligned storage and disjoint writable regions. The loader supplies the checked code and constants. Concurrent callers must respect shared input and exclusive workspace, stack and output borrows.
- Including nested calls, reserve 2816 bytes on x86-64 (including the return address), 3008 on ARM64 and 3088 on RISC-V. The [instruction budgets](../../lean/verification-scope.json) include the XMD cost for 256 bytes of output.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_bls_hash_to_g2_point`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `message`, `dst`, `work`, `point`.

## Type `G2Affine`

The affine coordinates of a point of E2.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `x0` | 48 bytes | c0 of x, a big-endian number |
| 48 | `x1` | 48 bytes | c1 of x, a big-endian number |
| 96 | `y0` | 48 bytes | c0 of y, a big-endian number |
| 144 | `y1` | 48 bytes | c1 of y, a big-endian number |

### Rules

- 192 bytes. Each number is below p.

## Type `H2cScratch`

The workspace of the hash.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `work` | bytes | Written and read by the function |

### Rules

- The buffer starts at a multiple of 8.
- `size` is at least `CRYPTO_BLS_H2C_SCRATCH` + `count` of the message + `count` of the DST.

## Constant `CRYPTO_BLS_H2C_SCRATCH`

The fixed part of the `size` of an `H2cScratch`.

## Constant `CRYPTO_BLS_XMD_LENGTH`

`length` is above 255 * 32 = 8160 (RFC 9380 section 5.3.1, ell above 255).

## Constant `CRYPTO_BLS_POINT_AT_INFINITY`

The point is the point at infinity, which has no affine form.

## Test vectors

- cryptography-specs v0.3.0, `tests/cryptography/hash_to_curve`: `expand_message_xmd` and `hash_to_g2`, transcribed from RFC 9380 appendices J.10.1, K.1 and K.2
  - File: `tests/cryptography/hash_to_curve/SHA256SUMS` at commit `bb6dfe55198243682bc2eaf94611af2dbce1be6f`, SHA-256 `53a976d2f3c28548518ead50f32e6ccd4b90f0e969d933060afff157ba875933`, which pins each case file.
- cryptography-specs v0.3.0, `tests/cryptography/bls`, the handler `hash_to_G2`, from bls12-381-tests v0.1.2, with the DST `QUUX-V01-CS02-with-BLS12381G2_XMD:SHA-256_SSWU_RO_`
  - File: `tests/cryptography/bls/SHA256SUMS`, SHA-256 `beab1a4d6a7a32ab411850846500f20d592cacdbf541425efcfa311ac116d3cf`.
- Generated cases
  - `expand_message_xmd` with DSTs of 0, 1, 43, 50, 255, 256 and 300 bytes, and lengths 0, 1, 32, 33, 64, 255, 256, 257 and 8160; 8161 and 65535 as bad lengths. Expected results: RFC 9380 section 5.3.1 and section 5.3.3, written out with Python `hashlib` in [tests/generator/bls.py](../../tests/generator/bls.py).
  - The hash to G2 of 12 messages under those DSTs. Expected results: `py_arkworks_bls12381` 0.5.0, which the script checks against the rule of section 5.3.3 for each DST above 255 bytes.

## Results

<!-- CI generates the tick table for each function here. -->

### `crypto_bls_expand_message_xmd`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_hash_to_g2`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_xmd`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_fp_from_bytes64`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_bls_fp2_sgn0`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_bls_simple_swu`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_swu_g`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_bls_iso_map_g2`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_psi`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_bls_psi2`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_bls_g2_mul_neg_x`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_bls_clear_cofactor`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_bls_hash_to_g2_point`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
