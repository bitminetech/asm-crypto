# KZG

Trusted setup, and proofs of blobs.

## Contents

### Functions

- [`crypto_kzg_trusted_setup_of_bytes`](#function-crypto_kzg_trusted_setup_of_bytes): decodes the trusted setup.
- [`crypto_kzg_blob_to_kzg_commitment`](#function-crypto_kzg_blob_to_kzg_commitment): commits to a blob.
- [`crypto_kzg_compute_kzg_proof`](#function-crypto_kzg_compute_kzg_proof): proves the value of a blob's polynomial at a point.
- [`crypto_kzg_verify_kzg_proof`](#function-crypto_kzg_verify_kzg_proof): checks such a proof.
- [`crypto_kzg_compute_blob_kzg_proof`](#function-crypto_kzg_compute_blob_kzg_proof): proves a blob against its commitment.
- [`crypto_kzg_verify_blob_kzg_proof`](#function-crypto_kzg_verify_blob_kzg_proof): checks such a proof.
- [`crypto_kzg_verify_blob_kzg_proof_batch`](#function-crypto_kzg_verify_blob_kzg_proof_batch): checks several such proofs at once.
- [`crypto_kzg_compute_challenge`](#function-crypto_kzg_compute_challenge): computes the challenge of a blob and its commitment.
- [`crypto_kzg_fr_mul`](#function-crypto_kzg_fr_mul): multiplies two elements of Fr.
- [`crypto_kzg_fr_add`](#function-crypto_kzg_fr_add): adds two elements of Fr.
- [`crypto_kzg_fr_sub`](#function-crypto_kzg_fr_sub): subtracts two elements of Fr.
- [`crypto_kzg_fr_neg`](#function-crypto_kzg_fr_neg): negates an element of Fr.
- [`crypto_kzg_fr_pow`](#function-crypto_kzg_fr_pow): raises an element of Fr to a public power.
- [`crypto_kzg_fr_inverse`](#function-crypto_kzg_fr_inverse): computes 1 / a in Fr.
- [`crypto_kzg_fr_from_bytes`](#function-crypto_kzg_fr_from_bytes): reads 32 big-endian bytes as an element of Fr.
- [`crypto_kzg_fr_from_digest`](#function-crypto_kzg_fr_from_digest): reads a digest as an element of Fr.
- [`crypto_kzg_fr_from_u64`](#function-crypto_kzg_fr_from_u64): converts a u64 to an element of Fr.
- [`crypto_kzg_fr_canonical`](#function-crypto_kzg_fr_canonical): writes the value of an element of Fr.
- [`crypto_kzg_fr_to_bytes`](#function-crypto_kzg_fr_to_bytes): writes an element of Fr as 32 big-endian bytes.
- [`crypto_kzg_roots_of_unity`](#function-crypto_kzg_roots_of_unity): computes the roots of unity of a power-of-two order.
- [`crypto_kzg_bit_reversal`](#function-crypto_kzg_bit_reversal): puts entries in bit-reversed order.
- [`crypto_kzg_batch_inverse`](#function-crypto_kzg_batch_inverse): inverts many elements of Fr with one inversion.
- [`crypto_kzg_blob_to_poly`](#function-crypto_kzg_blob_to_poly): reads field elements from bytes.
- [`crypto_kzg_validate_g1`](#function-crypto_kzg_validate_g1): checks a commitment or a proof.
- [`crypto_kzg_challenge`](#function-crypto_kzg_challenge): computes the challenge of a blob and its commitment.
- [`crypto_kzg_g1_lincomb`](#function-crypto_kzg_g1_lincomb): computes a linear combination of points of G1.
- [`crypto_kzg_domain`](#function-crypto_kzg_domain): computes the bit-reversed 4096-th roots of unity.
- [`crypto_kzg_evaluate`](#function-crypto_kzg_evaluate): evaluates a polynomial in evaluation form.
- [`crypto_kzg_quotient_in_domain`](#function-crypto_kzg_quotient_in_domain): computes the quotient at a domain point.
- [`crypto_kzg_proof_impl`](#function-crypto_kzg_proof_impl): computes a proof and the value it proves.
- [`crypto_kzg_verify_impl`](#function-crypto_kzg_verify_impl): checks a proof against a commitment.

### Types

- [`KzgSettings`](#type-kzgsettings): the decoded trusted setup.
- [`Blob`](#type-blob): 4096 field elements.
- [`KzgFieldElement`](#type-kzgfieldelement): an element of Fr as 32 bytes.
- [`KzgCommitment`](#type-kzgcommitment): a commitment.
- [`KzgProof`](#type-kzgproof): a proof.
- [`BlobList`](#type-bloblist): a list of blobs.
- [`KzgCommitmentList`](#type-kzgcommitmentlist): a list of commitments.
- [`KzgProofList`](#type-kzgprooflist): a list of proofs.
- [`KzgScratch`](#type-kzgscratch): the workspace of a KZG function.
- [`FrElement`](#type-frelement): an element of Fr, in Montgomery form.

### Constants

- [`CRYPTO_KZG_SCRATCH`](#constant-crypto_kzg_scratch): the fixed part of a `KzgScratch`.
- [`CRYPTO_KZG_SCRATCH_PER_ENTRY`](#constant-crypto_kzg_scratch_per_entry): the part of a `KzgScratch` for each entry.
- [`CRYPTO_KZG_INVALID_COMMITMENT`](#constant-crypto_kzg_invalid_commitment): a commitment is not valid.
- [`CRYPTO_KZG_INVALID_PROOF`](#constant-crypto_kzg_invalid_proof): a proof is not valid.
- [`CRYPTO_KZG_LENGTH_MISMATCH`](#constant-crypto_kzg_length_mismatch): input lists have different lengths.
- [`CRYPTO_KZG_INVALID_TRUSTED_SETUP`](#constant-crypto_kzg_invalid_trusted_setup): the trusted setup does not decode.

## Spec

- Document: [cryptography-specs v0.3.0](https://github.com/ethereum/cryptography-specs/tree/bb6dfe55198243682bc2eaf94611af2dbce1be6f/EthLib/Cryptography/Kzg), commit `bb6dfe55198243682bc2eaf94611af2dbce1be6f`.
- Section: `Constants.lean`, `Errors.lean`, `BitReversal.lean`, `Fft.lean`, `Polynomials.lean`, `TrustedSetup.lean` and `Core.lean`, and `Exports/Kzg.lean` (`computeChallengeExport`).
- EIP-4844 adds these functions at the Dencun fork. The cell functions of EIP-7594 are in [kzg-cells.md](kzg-cells.md).
- Fr is the field of integers mod r, the order of G1 and G2 ([bls12-381.md](bls12-381.md)). A blob holds the values of a polynomial p of degree below 4096 at the 4096-th roots of unity, in bit-reversed order: value i is p(omega_i), with omega_i entry i of the bit-reversed powers of 7^((r - 1) / 4096).
- A commitment to p is [p(s)] in G1, for the secret s of the trusted setup: the sum of p(omega_i) times the Lagrange points of the setup.
- The trusted setup is the output of the KZG ceremony, `trusted_setup_4096.json` of consensus-specs, which `TrustedSetupData.lean` holds as hex strings. It is trusted, not proved.
- The spec does not run in constant time. No function here takes secret data.

## Function `crypto_kzg_trusted_setup_of_bytes`

Decodes the trusted setup from its compressed points (`TrustedSetup.ofBytes`).

### Signature

```
crypto_kzg_trusted_setup_of_bytes(g1_lagrange, g1_monomial, g2_monomial, settings) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `g1_lagrange` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `g1_monomial` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `g2_monomial` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `settings` | output | `KzgSettings` |

### Returns

- `CRYPTO_OK`: `settings` holds the setup.
- `CRYPTO_KZG_INVALID_TRUSTED_SETUP`: the `count` of `g1_lagrange` or `g1_monomial` is not 196608, the `count` of `g2_monomial` is not 6240, or a point does not decompress. `settings` then holds no valid value.

### Caller must

- Pass valid `ByteList` values. They are not checked.
- Keep `settings` apart from the inputs.

### Function does

- Checks the three counts first.
- Decompresses the 4096 Lagrange points, the 4096 monomial points of G1 and the 65 points of G2 with `G1.uncompress` and `G2.uncompress`. As in the spec, it checks that each point is on its curve, not that it is in its subgroup.
- Writes Lagrange point i at position rev(i), with rev the reversal of 12 bits (`bitReversalPermutation`), and the other points in order.

### Function never

- Reads more than the `ByteList` headers and their `count` bytes.
- Writes more than `settings` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 1888 bytes on x86-64 (return address included), 2016 bytes on ARM64, 2144 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_trusted_setup_of_bytes` (`_crypto_kzg_trusted_setup_of_bytes` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `g1_lagrange`, `g1_monomial`, `g2_monomial`, `settings`.

### Reference

The [Lean reference](../../lean/Reference/KzgTrustedSetupOfBytes.lean) checks all three input lengths and calls [EthLib TrustedSetup.ofBytes at 784bccaf](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/TrustedSetup.lean) on consecutive 48-byte and 96-byte blocks.

### Proofs

- The [ARM64](../../lean/Proofs/KzgTrustedSetupOfBytes/ARMEqual.lean), [x86-64](../../lean/Proofs/KzgTrustedSetupOfBytes/X86Equal.lean) and [RISC-V](../../lean/Proofs/KzgTrustedSetupOfBytes/RISCVEqual.lean) proofs cover the length checks, three decompression loops, 12-bit reversal and early failure returns.
- The [expected statements](../../tests/runner/lean/ExpectedKzgTrustedSetupOfBytesStandard.lean) check the status, all 8,257 Jacobian points on success, the ABI, the memory frame and instruction bounds. The [linked-image checker](../../tests/runner/check_kzg_trusted_setup_of_bytes_linked_images.py) binds the three call sites and both decoder images to the archive and linked build.
- The caller supplies the public input bytes, valid buffer layouts and exclusive settings and stack storage. The loader supplies the selected code profile and linked literals. The environment respects borrowed memory throughout the call and supplies the RISC-V machine and scheduling conditions.

## Function `crypto_kzg_blob_to_kzg_commitment`

Computes the commitment to the polynomial of a blob (`blobToKzgCommitment`).

### Signature

```
crypto_kzg_blob_to_kzg_commitment(settings, blob, scratch, commitment) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `settings` | input | `KzgSettings` |
| `blob` | input | `Blob` |
| `scratch` | scratch | `KzgScratch` |
| `commitment` | output | `KzgCommitment` |

### Returns

- `CRYPTO_OK`: `commitment` holds the commitment.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` bytes. The output and scratch stay unchanged.
- `CRYPTO_INVALID_ENCODING`: a field element of the blob is r or more (`blobToPolynomial`). The output stays unchanged. Scratch may contain a parsed prefix.

### Caller must

- Pass a `settings` that `crypto_kzg_trusted_setup_of_bytes` wrote.
- Keep the 4096 bit-reversed Lagrange points in canonical, on-curve projective form.
- Supply 1198368 readable settings bytes, 131072 readable blob bytes and 48 writable commitment bytes. Align settings, scratch and commitment to 8 bytes.
- Supply at least the 8-byte scratch header. Set its little-endian size to the independently established accessible extent, including the header.
- Treat the blob, addresses, profile, return link, read-only mapping and capacity as public. Protect temporary storage and control disclosure of the result and invocation timing.
- Keep `scratch` and `commitment` apart from each other and from the inputs.

### Function does

- Checks `scratch` first, then the blob.
- Computes the sum of p_i times Lagrange point i of `settings` (`g1LincombPoints`) with `crypto_kzg_g1_lincomb`.
- Writes the compressed sum (`G1.compress`).

### Function never

- Reads more than `settings`, `blob` and the `size` field of `scratch`.
- Writes more than `scratch`, `commitment` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 1560 bytes on x86-64 (return address included), 1616 bytes on ARM64, 1728 bytes on RISC-V, callees included.
- Sufficient scratch is 2097152 bytes. The instruction bounds including callees are 8164870295 on x86-64, 3705849710 on ARM64 and 7011819500 on RISC-V.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_blob_to_kzg_commitment` (`_crypto_kzg_blob_to_kzg_commitment` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `settings`, `blob`, `scratch`, `commitment`.

### Proofs

The [equal declarations](../../lean/Proofs/KzgBlobToKzgCommitmentEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgBlobToKzgCommitment.lean) cover all seven targets and six accelerated profiles against the pinned EthLib [blobToKzgCommitment](../../lean/Imports/ethlib/EthLib/Cryptography/Kzg/Core.lean). The external caller establishes the memory, setup and ABI conditions above. Concurrent calls may share immutable inputs. Each call owns its scratch, output and stack until return. The instruction and address traces depend only on the public inputs under the target timing model.

The [artifact check](../../tests/runner/check_kzg_blob_to_kzg_commitment_linked_images.py) binds the wrapper, parser, linear combination, compression and their transitive dependencies. The loader preserves the checked code, call targets, constants and RISC-V fetch suffix.

## Function `crypto_kzg_compute_kzg_proof`

Computes the proof that p(z) = y for the polynomial p of a blob, and y (`computeKzgProof`).

### Signature

```
crypto_kzg_compute_kzg_proof(settings, blob, z, scratch, proof, y) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `settings` | input | `KzgSettings` |
| `blob` | input | `Blob` |
| `z` | input | `KzgFieldElement` |
| `scratch` | scratch | `KzgScratch` |
| `proof` | output | `KzgProof` |
| `y` | output | `KzgFieldElement` |

### Returns

- `CRYPTO_OK`: `proof` and `y` hold the proof and p(z).
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` bytes. Nothing is written.
- `CRYPTO_INVALID_ENCODING`: a field element of the blob, or z, is r or more. The proof and y stay unchanged. Decoding may have written to scratch.

### Caller must

- Pass a `settings` that `crypto_kzg_trusted_setup_of_bytes` wrote.
- Set the `size` field of `scratch` to its buffer size.
- Keep `scratch`, `proof` and `y` apart from each other and from the inputs.

### Function does

- Checks `scratch` first, then the blob, then z.
- Computes y = p(z) (`evaluatePolynomialInEvaluationForm`): p_i when z = omega_i, else (z^4096 - 1) / 4096 times the sum of p_i omega_i / (z - omega_i), with one batch inversion.
- Computes the quotient q_i = (p_i - y) / (omega_i - z) for each i, and for the i with omega_i = z, the sum over j != i of (p_j - y) omega_j / (z (z - omega_j)) (`computeQuotientEvalWithinDomain`).
- Writes the compressed sum of q_i times Lagrange point i, and y as 32 big-endian bytes (`computeKzgProofImpl`).

### Function never

- Reads more than `settings`, `blob`, `z` and the `size` field of `scratch`.
- Writes more than `scratch`, `proof`, `y` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 1616 bytes on x86-64 (return address included), 1712 bytes on ARM64, 1840 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_compute_kzg_proof` (`_crypto_kzg_compute_kzg_proof` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `settings`, `blob`, `z`, `scratch`, `proof`, `y`.

## Function `crypto_kzg_verify_kzg_proof`

Checks a proof that p(z) = y for the polynomial p of a commitment (`verifyKzgProof`).

### Signature

```
crypto_kzg_verify_kzg_proof(settings, commitment, z, y, proof, scratch, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `settings` | input | `KzgSettings` |
| `commitment` | input | `KzgCommitment` |
| `z` | input | `KzgFieldElement` |
| `y` | input | `KzgFieldElement` |
| `proof` | input | `KzgProof` |
| `scratch` | scratch | `KzgScratch` |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Returns

- `CRYPTO_OK`: `valid` holds 1 or 0.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` bytes. Nothing is written.
- `CRYPTO_KZG_INVALID_COMMITMENT`: the commitment breaks the rule of `KzgCommitment`. Nothing is written.
- `CRYPTO_KZG_INVALID_PROOF`: the proof breaks the rule of `KzgProof`. Nothing is written.
- `CRYPTO_INVALID_ENCODING`: z or y is r or more. Nothing is written.

### Caller must

- Pass a `settings` that `crypto_kzg_trusted_setup_of_bytes` wrote.
- Set the `size` field of `scratch` to its buffer size.
- Keep `scratch` and `valid` apart from each other and from the inputs.

### Function does

- Checks `scratch` first, then the commitment, z, y and the proof, returning the first error (`validateKzgG1Point`, `bytesToBlsField`).
- Writes 1 when e(C - [y], -[1]) e(proof, [s] - [z]) = 1, else 0 (`verifyKzgProofWith`): [y] is y times the generator of G1, [1] the generator of G2, and [s] G2 point 1 of `settings`.

### Function never

- Reads more than `settings`, `commitment`, `z`, `y`, `proof` and the `size` field of `scratch`.
- Writes more than `scratch`, `valid` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 3824 bytes on x86-64 (return address included), 4048 bytes on ARM64, 4176 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_verify_kzg_proof` (`_crypto_kzg_verify_kzg_proof` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). On x86-64, `valid`, the seventh argument, is on the stack.
- Argument order: `settings`, `commitment`, `z`, `y`, `proof`, `scratch`, `valid`.

### Reference

The [Lean adapter](../../lean/Reference/KzgVerifyKzgProof.lean) uses [EthLib verifyKzgProof](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Core.lean#L240-L255). It checks capacity before calling EthLib and maps errors to the assembly status codes.

### Proofs

The [equal proofs](../../lean/Proofs/KzgVerifyKzgProofEqual.lean) cover the commitment, z, y and proof decoders in order and then the pairing verifier. On failure the verdict word stays unchanged. The scratch size header stays unchanged on every path. The [linked image check](../../tests/runner/check_kzg_verify_kzg_proof_linked_images.py) binds the wrapper and its five calls to the three child images. The loader must preserve those bytes and offsets.

The input encodings, settings, capacity and argument addresses are public. The caller controls preparation, timing, scratch reuse and disclosure of the verdict. The runtime supplies the registered ABI, borrowing, timing and RISC-V Sail conditions.

The instruction bounds include callees. They are 115,061,537 on ARM64, 176,505,851 on baseline x86-64, 127,126,613 on x86-64 with ADX and 262,435,300 on RISC-V.

## Function `crypto_kzg_compute_blob_kzg_proof`

Computes the proof of a blob at the challenge of the blob and its commitment (`computeBlobKzgProof`).

### Signature

```
crypto_kzg_compute_blob_kzg_proof(settings, blob, commitment, scratch, proof) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `settings` | input | `KzgSettings` |
| `blob` | input | `Blob` |
| `commitment` | input | `KzgCommitment` |
| `scratch` | scratch | `KzgScratch` |
| `proof` | output | `KzgProof` |

### Returns

- `CRYPTO_OK`: `proof` holds the proof.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` bytes. Nothing is written.
- `CRYPTO_KZG_INVALID_COMMITMENT`: the commitment breaks the rule of `KzgCommitment`. The proof stays unchanged. Validation may have written to scratch.
- `CRYPTO_INVALID_ENCODING`: a field element of the blob is r or more. The proof stays unchanged. Parsing may have written to scratch.

### Caller must

- Pass a `settings` that `crypto_kzg_trusted_setup_of_bytes` wrote.
- Set the `size` field of `scratch` to its buffer size.
- Keep `scratch` and `proof` apart from each other and from the inputs.

### Function does

- Checks `scratch` first, then the commitment, then the blob.
- Computes z, the challenge of `crypto_kzg_compute_challenge`, and writes the proof of `crypto_kzg_compute_kzg_proof` at z.
- Does not check that the commitment is the one of the blob, as in the spec.

### Function never

- Reads more than `settings`, `blob`, `commitment` and the `size` field of `scratch`.
- Writes more than `scratch`, `proof` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 1952 bytes on x86-64 (return address included), 2112 bytes on ARM64, 2256 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_compute_blob_kzg_proof` (`_crypto_kzg_compute_blob_kzg_proof` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `settings`, `blob`, `commitment`, `scratch`, `proof`.

## Function `crypto_kzg_verify_blob_kzg_proof`

Checks the proof of a blob against its commitment (`verifyBlobKzgProof`).

### Signature

```
crypto_kzg_verify_blob_kzg_proof(settings, blob, commitment, proof, scratch, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `settings` | input | `KzgSettings` |
| `blob` | input | `Blob` |
| `commitment` | input | `KzgCommitment` |
| `proof` | input | `KzgProof` |
| `scratch` | scratch | `KzgScratch` |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Returns

- `CRYPTO_OK`: `valid` holds 1 or 0.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` bytes. Nothing is written.
- `CRYPTO_KZG_INVALID_COMMITMENT`: the commitment breaks the rule of `KzgCommitment`. Nothing is written.
- `CRYPTO_INVALID_ENCODING`: a field element of the blob is r or more. Nothing is written.
- `CRYPTO_KZG_INVALID_PROOF`: the proof breaks the rule of `KzgProof`. Nothing is written.

### Caller must

- Pass a `settings` that `crypto_kzg_trusted_setup_of_bytes` wrote.
- Set the `size` field of `scratch` to its buffer size.
- Keep `scratch` and `valid` apart from each other and from the inputs.

### Function does

- Checks `scratch` first, then the commitment, the blob and the proof.
- Computes z, the challenge of `crypto_kzg_compute_challenge`, and y = p(z) as `crypto_kzg_compute_kzg_proof` does.
- Writes the result of the check of `crypto_kzg_verify_kzg_proof` on the commitment, z, y and the proof.

### Function never

- Reads more than `settings`, `blob`, `commitment`, `proof` and the `size` field of `scratch`.
- Writes more than `scratch`, `valid` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 3824 bytes on x86-64 (return address included), 4048 bytes on ARM64, 4176 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_verify_blob_kzg_proof` (`_crypto_kzg_verify_blob_kzg_proof` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `settings`, `blob`, `commitment`, `proof`, `scratch`, `valid`.

### Reference

The [Lean adapter](../../lean/Reference/KzgVerifyBlobKzgProof.lean) checks scratch capacity before calling [EthLib verifyBlobKzgProof](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Core.lean#L372-L391). It maps errors to the assembly status codes.

### Proofs

The [equal proofs](../../lean/Proofs/KzgVerifyBlobKzgProofEqual.lean) cover commitment validation, blob parsing, challenge derivation, polynomial evaluation, proof validation and pairing. Errors preserve the verdict word. Every path preserves the scratch size header. The [linked image check](../../tests/runner/check_kzg_verify_blob_kzg_proof_linked_images.py) binds six calls to five child images, including the selected challenge profile.

The setup, encoded inputs, capacity and argument addresses are public. The caller controls scratch reuse and disclosure of the verdict. The loader preserves linked code and data. The runtime supplies the registered ABI, borrowing, scheduling, timing and CPU conditions.

Including callees, the instruction bounds are 175,576,112 on baseline x86-64, 133,041,134 with ADX and 263,188,181 on RISC-V. ARM64 uses 114,164,074 plus the [SHA budget](../../lean/Proofs/KzgChallenge/ARMHardwareBudget.lean) for the call addresses.

## Function `crypto_kzg_verify_blob_kzg_proof_batch`

Checks the proofs of several blobs against their commitments at once (`verifyBlobKzgProofBatch`).

### Signature

```
crypto_kzg_verify_blob_kzg_proof_batch(settings, blobs, commitments, proofs, scratch, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `settings` | input | `KzgSettings` |
| `blobs` | input | `BlobList` |
| `commitments` | input | `KzgCommitmentList` |
| `proofs` | input | `KzgProofList` |
| `scratch` | scratch | `KzgScratch` |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Returns

- `CRYPTO_OK`: `valid` holds 1 or 0.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` + `CRYPTO_KZG_SCRATCH_PER_ENTRY` * n bytes, with n the `count` of `blobs`. Nothing is written.
- `CRYPTO_KZG_LENGTH_MISMATCH`: the `count` of `commitments` or of `proofs` differs from n. Nothing is written.
- `CRYPTO_KZG_INVALID_COMMITMENT`, `CRYPTO_INVALID_ENCODING` or `CRYPTO_KZG_INVALID_PROOF`: the first failed check of the triples, in order. Nothing is written.

### Caller must

- Pass a `settings` that `crypto_kzg_trusted_setup_of_bytes` wrote.
- Pass valid lists. They are not checked.
- Set the `size` field of `scratch` to its buffer size.
- Keep `scratch` and `valid` apart from each other and from the inputs.

### Function does

- Checks `scratch` first, then the counts, then each triple in order: its commitment, its blob, then its proof.
- Computes z_i, the challenge of blob i and commitment i, and y_i = p_i(z_i).
- Computes r, SHA-256 of "RCKZGBATCH___V1_" || I2OSP(4096, 8) || I2OSP(n, 8) || C_i || z_i || y_i || proof_i for each i, as a number mod r (`computeVerifyKzgProofBatchChallenge`).
- Writes 1 when e(sum r^i proof_i, -[s]) e(sum r^i (C_i - [y_i]) + sum r^i z_i proof_i, [1]) = 1, else 0. An empty batch gives 1.

### Function never

- Reads more than `settings`, the list headers and their entries, and the `size` field of `scratch`.
- Writes more than `scratch`, `valid` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 3856 bytes on x86-64 (return address included), 4032 bytes on ARM64, 4064 bytes on RISC-V, callees included. The RISC-V wrapper returns 48 bytes of local storage to the stack before the pairing check.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_verify_blob_kzg_proof_batch` (`_crypto_kzg_verify_blob_kzg_proof_batch` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `settings`, `blobs`, `commitments`, `proofs`, `scratch`, `valid`.

### Reference

- [Lean reference and status mapping](../../lean/Reference/KzgVerifyBlobKzgProofBatch.lean)

### Proofs

The [batch calculation](../../lean/Proofs/KzgVerifyBlobKzgProofBatch/Result.lean)
proves that each accepted row extends all six arrays together. After a successful
scan, the reference returns the pairing result for the three weighted sums.
The [transcript proof](../../lean/Proofs/KzgVerifyBlobKzgProofBatch/Challenge.lean)
covers the challenge bytes, digest conversion and separate SHA input and output regions.

The [`equal` claim](../../tests/runner/lean/ExpectedKzgVerifyBlobKzgProofBatchStandard.lean)
covers ARM64, x86-64 with and without ADX, and RISC-V.
The [verification scope](../../lean/verification-scope.json) records the
target profiles, bounds, callees and loader requirements.
The proof follows validation, the transcript, the weighted sums and the pairing through the ABI return.

The two runs agree on the setup, input bytes, lengths, capacity, layout,
stack pointer and return address. Previous output, scratch payload and
uninitialised stack bytes may differ. The caller controls input preparation,
invocation timing and subsequent disclosure of the results. The timing
claim covers modeled instruction observations.
The [runner](../../tests/runner/check_kzg_verify_blob_kzg_proof_batch_supporting_proofs.sh)
checks the linked code, ABI vectors, theorem types, axioms and fresh kernel replay.

## Function `crypto_kzg_compute_challenge`

Computes the Fiat-Shamir challenge of a blob and its commitment (`computeChallenge`, `computeChallengeExport`).

### Signature

```
crypto_kzg_compute_challenge(blob, commitment, scratch, challenge) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `blob` | input | `Blob` |
| `commitment` | input | `KzgCommitment` |
| `scratch` | scratch | `KzgScratch` |
| `challenge` | output | `KzgFieldElement` |

### Returns

- `CRYPTO_OK`: `challenge` holds the challenge.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` bytes. The challenge output is unchanged.
- `CRYPTO_INVALID_ENCODING`: a field element of the blob is r or more. The challenge output is unchanged.
- `CRYPTO_KZG_INVALID_COMMITMENT`: the commitment breaks the rule of `KzgCommitment`. The challenge output is unchanged.

### Caller must

- Provide at least eight bytes for the scratch header and set `size` to the actual buffer size.
- Keep `scratch` and `challenge` apart from each other and from the inputs. Keep both writable buffers apart from the stack, code and constants.
- Align the blob, commitment and scratch to eight bytes.
- Treat the blob, commitment, capacity, buffer addresses, stack, return link, immutable mapping and selected image as public.

### Function does

- Checks `scratch` first, then the blob, then the commitment, as `computeChallengeExport` does.
- Computes SHA-256 of "FSBLOBVERIFY_V1_" || I2OSP(4096, 16) || blob || commitment, takes it as a big-endian number mod r (`hashToBlsField`), and writes it as 32 big-endian bytes.

### Function never

- Uses any initial scratch bytes other than the `size` field.
- Writes more than `scratch`, `challenge` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 2640 bytes on x86-64 (return address included), 2832 bytes on ARM64, 2992 bytes on RISC-V, callees included.
- Instruction bounds include all callees. They are 22069700 on baseline x86-64, 18647570 on accelerated x86-64, 35642574 on RISC-V and 17924253 plus the [public SHA-256 trace bound](../../lean/Proofs/KzgChallenge/ARMHardwareBudget.lean) on ARM64.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_compute_challenge` (`_crypto_kzg_compute_challenge` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `blob`, `commitment`, `scratch`, `challenge`.

### Reference

The [Lean reference](../../lean/Reference/KzgComputeChallenge.lean) checks capacity before parsing the blob and validating the commitment. It encodes the result of EthLib’s [computeChallenge](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Core.lean#L86) in big-endian order.

### Proofs

The [equal proofs](../../lean/Proofs/KzgComputeChallengeEqual.lean) cover the [expected statements](../../tests/runner/lean/ExpectedKzgComputeChallenge.lean) for the seven targets and six accelerated profiles. The [linked image checks](../../tests/runner/check_kzg_compute_challenge_linked_images.py) bind all four calls and their dependencies. The loader preserves code, constants, relative placement and RISC-V fetch suffixes.

## Function `crypto_kzg_fr_mul`

Computes a * b / 2^256 mod r, the Montgomery product (`Fr.mul`).

### Signature

```
crypto_kzg_fr_mul(a, b, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | Any 256-bit little-endian value |
| `b` | input | Canonical `FrElement` |
| `result` | output | Canonical `FrElement` |

### Caller must

- Supply a 32-byte little-endian value for `a` and a canonical 32-byte little-endian Montgomery representative of Fr for `b`.
- Provide two readable input regions and a writable 32-byte result region. The read-only inputs may overlap each other. The result must be disjoint from both inputs.

### Function does

- Runs CIOS on 4 limbs: for each limb b_i of b, adds a * b_i to T, then q * r with q = T_0 * (-r^-1 mod 2^64), and drops the low limb of T.
- Subtracts r once when T is r or more, which gives a number below r when b is below r.
- Writes the exact 32-byte little-endian Montgomery result and returns `CRYPTO_OK` in the full 64-bit result register.

### Function never

- Branches or picks an address based on either input value.
- Writes more than `result` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 0 bytes on ARM64, 80 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fr_mul`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `a`, `b`, `result`.

### Reference

- Inverse-radix decoding sends the input and output words to multiplication in `EthLib.Cryptography.Bls.Fr` pinned at `784bccaf1632af158cbe8fd7c056137cfd6c47b8`. [Montgomery bytes](../../lean/Reference/KzgFrMul.lean), [EthLib correspondence](../../lean/Reference/KzgFrMulEthLib.lean)

### Proofs

- `equal` proves the Montgomery product, the ABI frame, equal public traces and costs for arbitrary public cost functions, and the bound linked constants. [Typed obligations](../../tests/runner/lean/ExpectedKzgFrMul.lean), [ARM64 statement](../../lean/Proofs/KzgFrMul/ARMEqual.lean), [x86-64 statement](../../lean/Proofs/KzgFrMul/X86Equal.lean), [RV64 statement](../../lean/Proofs/KzgFrMul/RISCVEqual.lean)

## Function `crypto_kzg_fr_add`

Adds two canonical BLS12-381 scalar-field elements in Montgomery representation.

### Signature

```
crypto_kzg_fr_add(a, b, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | `FrElement` |
| `b` | input | `FrElement` |
| `result` | output | `FrElement` |

### Returns

The full 64-bit status is `CRYPTO_OK` (0).

### Caller must

- Supply two readable, 8-byte-aligned 32-byte canonical little-endian Montgomery representatives. The two inputs may overlap.
- Provide an independently writable, 8-byte-aligned 32-byte result disjoint from both inputs, the code, constants and stack.
- Keep the call's borrowed memory valid and respect its shared and exclusive permissions for the invocation.

### Function does

- Writes the exact canonical Montgomery representative of the sum and preserves both inputs.
- Uses a public straight-line instruction and access trace. The operand bytes are secret and the result bytes are the only data output. The caller controls preparation, invocation timing and any disclosure of the result.

### Limits

The leaf uses an 8-byte return slot on x86-64 and no stack memory on ARM64 or RV64GC.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fr_add`, local to the BLS12-381 object.
- Convention: the core ABI on Linux, macOS and Windows. The full status is returned in the integer return register.
- Argument order: `a`, `b`, `result`.

### Reference

The reference calls Ethereum EthLib's BLS12-381 `Fr` addition at revision `784bccaf1632af158cbe8fd7c056137cfd6c47b8`, with its little-endian codec. Multiplication by the Montgomery radix commutes with scalar-field addition. [Lean reference](../../lean/Reference/KzgFrAdd.lean)

### Proofs

`equal` starts in the original caller state and checks exact result bytes, the ABI frame, and the public trace under permitted interleavings. The linked checks bind the code and modulus on all thirteen baseline and accelerated profiles and resolve all five production call sites. RV64GC checks Sail execution and system-register agreement. [Typed expected statement](../../tests/runner/lean/ExpectedKzgFrAdd.lean)

## Function `crypto_kzg_fr_sub`

Subtracts two canonical BLS12-381 scalar-field elements in Montgomery representation.

### Signature

```
crypto_kzg_fr_sub(a, b, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | `FrElement` |
| `b` | input | `FrElement` |
| `result` | output | `FrElement` |

### Returns

The full 64-bit status is `CRYPTO_OK` (0).

### Caller must

- Supply two readable, 8-byte-aligned 32-byte canonical little-endian Montgomery representatives. The two inputs may overlap.
- Provide an independently writable, 8-byte-aligned 32-byte result disjoint from both inputs, the code, constants and stack.
- Keep the call's borrowed memory valid and respect its shared and exclusive permissions for the invocation.

### Function does

- Writes the exact canonical Montgomery representative of the difference and preserves both inputs.
- Uses a public straight-line instruction and access trace. The operand bytes are secret and the result bytes are the only data output. The caller controls preparation, invocation timing and any disclosure of the result.

### Limits

The leaf uses an 8-byte return slot on x86-64 and no stack memory on ARM64 or RV64GC.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fr_sub`, local to the BLS12-381 object.
- Convention: the core ABI on Linux, macOS and Windows. The full status is returned in the integer return register.
- Argument order: `a`, `b`, `result`.

### Reference

The reference calls Ethereum EthLib's BLS12-381 `Fr` subtraction at revision `784bccaf1632af158cbe8fd7c056137cfd6c47b8`, with its little-endian codec. The proof checks that decoding the returned representative gives the EthLib subtraction of the decoded operands. [Lean reference](../../lean/Reference/KzgFrSubEthLib.lean)

### Test vectors

The direct suite checks borrow boundaries, zero, equal operands, seeded random operands and shared input storage against integer subtraction modulo the pinned scalar modulus. [Direct test](../../tests/runner/test_kzg_fr_sub_native.py)

### Proofs

`equal` starts in the original caller state and checks exact result bytes, the ABI frame, and the public trace under permitted interleavings. The linked checks bind the code and modulus on all thirteen baseline and accelerated profiles and resolve all eight production call sites. RV64GC checks Sail execution and system-register agreement. [Typed expected statement](../../tests/runner/lean/ExpectedKzgFrSub.lean)

## Function `crypto_kzg_fr_neg`

Negates a canonical BLS12-381 scalar-field element. Zero maps to zero.

### Signature

```
crypto_kzg_fr_neg(a, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | secret input | `FrElement` |
| `result` | output | `FrElement` |

### Returns

Returns unsigned 64-bit status zero for every valid input.

### Caller must

- Supply the complete 32-byte canonical little-endian Montgomery representative of `a`, including zero. Both pointers start on 8-byte boundaries and have independently established 32-byte accessible extents.
- Supply a writable output disjoint from the input, code, constants, and callee stack. Borrow the input for reading and the result exclusively until return. Keep both mapped and protect them from conflicting concurrent accesses.
- Provide ABI-valid entry and return linkage, with the loader's exact linked code and read-only scalar modulus. The x86-64 caller supplies the readable 8-byte return slot and a canonical return address. The ARM64 and RV64GC caller supplies an aligned link and stack.
- Keep the scalar and result secret as required by the application, including during preparation, invocation, and use of the result.

### Function does

- Writes the canonical representative of the additive inverse in `result` and returns the unsigned 64-bit status zero.
- Preserves the input and borrowed bytes outside the output. The routine returns once and ends the borrow. Providing the required fixed extents leaves no recovery operation.

### Function never

- Reads old output bytes, uses scratch space, allocates stack storage, or selects an address or branch based on the scalar.
- Makes another call, performs an OS operation, changes protection or ownership, publishes an action, or retains buffers or pending work after return.

### Trace and disclosure

The code location, linked constants, pointer addresses, stack pointer and return linkage are public. The scalar and its negation are secret, with disclosure of the negation to the output owner. The coupled traces cover modeled instruction and data addresses. The timing profile assumes value-independent costs for the checked scalar instructions. The ISA and hardware correspondence for that profile, truthful reporting of environment accesses, and physical ARM FPCR framing are platform assumptions.

### Reference and proof

The reference uses the Ethereum EthLib BLS12-381 `Fr` additive inverse and its little-endian byte-order codec at revision `784bccaf1632af158cbe8fd7c056137cfd6c47b8`. Modular membership and exact output bytes are proved for all canonical inputs. [Lean reference](../../lean/Reference/KzgFrNeg.lean)

The `equal` proof starts from the actual caller state and derives a scoped borrow under unrestricted unrelated permissions. It proves execution under permitted interleavings and binds the leaf and its literal to thirteen baseline and accelerated linked profiles. RV64GC uses Sail execution with register and system agreement. [Typed expected statement](../../tests/runner/lean/ExpectedKzgFrNeg.lean)

### Limits

| Core profile | Modeled instructions | Stack bytes touched |
|---|---:|---:|
| x86-64 | 24 | 8 for return linkage |
| ARM64 | 22 | 0 |
| RV64GC | 46 | 0 |

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fr_neg`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). The ABI integer return register carries unsigned 64-bit status zero.
- Argument order: `a`, `result`.

## Function `crypto_kzg_fr_pow`

Computes the EthLib scalar-field power for a public exponent.

### Signature

```
crypto_kzg_fr_pow(base, exponent, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `base` | input | Canonical Montgomery `FrElement` |
| `exponent` | input | Unsigned 256-bit little-endian integer |
| `result` | output | Canonical Montgomery `FrElement` |

### Returns

Status `0` on every valid call. The entire 32-byte result is initialized.
The exponent-zero result is Montgomery one, including for a zero base.

### Caller must

- Supply three readable or writable 32-byte ranges as indicated, with 8-byte-aligned pointers.
- Keep the output disjoint from the inputs, code, constants and callee stack. The two read-only inputs may overlap.
- Supply a base strictly below the scalar-field modulus. Every 256-bit exponent is accepted.
- Treat the exponent, input and output addresses, stack address, return address and linked code placement as public.
- Keep the base, result buffer and callee stack private when they hold confidential data. Grant read access to the inputs and linkage and read/write access to the result and callee stack for the duration of the call. Keep the lent data and executable code stable against interfering accesses.

### Function does

- Scans the public exponent and performs the resulting sequence of squarings and multiplications.
- Preserves input bytes and the ABI-preserved state. Returns the canonical Montgomery result and status zero.
- For calls with the same public exponent and geometry, the instruction and address observations are independent of the base. Timing follows the same observations in the supported ISA timing models.

### Function never

- Branches, chooses an address or varies the modeled execution time based on the secret base.
- Discloses base-dependent data through status or effects outside the private result and callee stack.
- Modifies the inputs or accesses memory beyond the supplied call regions and linked code and constants.
- Performs OS operations or retains pointers.

### Effects

- Writes only the result and callee stack. Performs no OS operations and retains no pointers.

### Limits

- The stack footprint, including nested scalar multiplication, is at most 208 bytes on x86-64 including the incoming return slot, 192 bytes on ARM64, and 288 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fr_pow`.
- Linkage is local to the assembly object.
- Convention follows the core ABI for each ISA. The ABI integer return register carries unsigned 64-bit status zero.
- Argument order: `base`, `exponent`, `result`.

### Proofs

- `equal` on all 13 supported linked profiles uses the [expected Lean statement](../../tests/runner/lean/ExpectedKzgFrPow.lean).
- [Lean Fr exponentiation reference](../../lean/Reference/KzgFrPow.lean).
- [ARM64 equal proof](../../lean/Proofs/KzgFrPow/ARMQualified.lean).
- [x86-64 equal proof](../../lean/Proofs/KzgFrPow/X86Equal.lean).
- [ARM64 FPCR frame](../../lean/Proofs/KzgFrPow/ARMFPCR.lean).
- [RV64 equal proof](../../lean/Proofs/KzgFrPow/RISCVEqual.lean).

## Function `crypto_kzg_fr_inverse`

Computes the inverse of a canonical Montgomery scalar. Zero maps to zero.

### Signature

```
crypto_kzg_fr_inverse(a, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | `FrElement` |
| `result` | output | `FrElement` |

### Returns

- `CRYPTO_OK` when the result is written, including for zero input.

### Caller must

- Supply a readable canonical 32-byte Montgomery scalar and a separately borrowed, disjoint writable 32-byte result.
- Keep the shared byte regions stable and reserve the result and scratch stack against conflicting accesses for the call.
- Follow the core ABI for return state and stack alignment, and supply readable, writable scratch storage.
- Align the input and result to 8 bytes on ARM64 and RISC-V. x86-64 accepts byte-aligned input and result.

### Function does

- Raises the decoded scalar to the fixed exponent r − 2 using `crypto_kzg_fr_pow`.
- Writes the entire canonical Montgomery encoding of the pinned EthLib `Fr.inverse` and preserves platform ABI state.
- Returns the full success status `CRYPTO_OK`.

### Function never

- Writes the input or any byte outside the result and scratch stack.
- Makes an OS call.
- Branches, chooses an address or varies modeled timing with the scalar contents at fixed public call state.
- Discloses the scalar through status or effects outside the private result and scratch stack.

### Effects

- Keep the scalar, result and scratch stack private if the scalar is confidential. Treat code placement, the input and output addresses, the stack address and the return address as public.
- The result and scratch stack are the only regions written. The caller retains ownership of both.

### Limits

- Scratch stack is 208 bytes on x86-64 including the incoming return slot, 192 bytes on ARM64, and 288 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fr_inverse`, local to its object.
- Convention: the core ABI (ARCHITECTURE.md section 6).
- Argument order: `a`, `result`.

### Reference

- [Lean Fr inversion reference](../../lean/Reference/KzgFrInverse.lean).

### Proofs

- `kzg_fr_inverse_equal`: refines pinned EthLib inversion and preserves the core ABI, local memory scope and paired timing on all 13 supported linked profiles. Statement: [ExpectedKzgFrInverse.lean](../../tests/runner/lean/ExpectedKzgFrInverse.lean).
- [ARM64 proof and FPCR frame](../../lean/Proofs/KzgFrInverse/ARMQualified.lean).
- [x86-64 proof](../../lean/Proofs/KzgFrInverse/X86Qualified.lean).
- [RV64 proof with Sail retirement](../../lean/Proofs/KzgFrInverse/RISCVQualified.lean).

## Function `crypto_kzg_fr_from_bytes`

Reads 32 big-endian bytes as an element of Fr (`Fr.fromBytesBE`, `bytesToBlsField`).

### Signature

```
crypto_kzg_fr_from_bytes(bytes, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | `KzgFieldElement` |
| `result` | output | `FrElement` |

### Returns

- `CRYPTO_OK`: `result` holds the element.
- `CRYPTO_INVALID_ENCODING`: the number is r or more. Nothing is written.

### Caller must

- Provide a readable 32-byte input and a writable 32-byte output.
- Align the output to 8 bytes on RISC-V.
- Keep the output and call stack disjoint from the input, code and constants.

### Function does

- Checks that the number is below r.
- Converts it with a Montgomery product by 2^512 mod r using `crypto_kzg_fr_mul`.

### Function never

- Writes more than `result` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 128 bytes on ARM64, 144 bytes on RISC-V.
- Reserve 136 writable bytes below the stack pointer on x86-64 and a separate 8-byte readable return slot. Reserve 128 writable stack bytes on ARM64 and 224 on RISC-V. These bounds include the multiplication call.

### Reference

- [Pinned EthLib canonical scalar parser](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Fr.lean).
- [Lean reference and pinned parser correspondence](../../lean/Reference/KzgFrFromBytes.lean).

### Proofs

- `equal`: For each 32-byte public encoding, the returned status agrees with EthLib's parser. On success the output is canonical and its inverse-radix decode is the parsed element. On failure every output byte retains its original value. [Expected statement](../../tests/runner/lean/ExpectedKzgFrFromBytes.lean).

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fr_from_bytes`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `bytes`, `result`.

## Function `crypto_kzg_fr_from_digest`

Converts a 32-byte big-endian digest to the canonical Montgomery representation of `Fr.ofNat`.

### Signature

```
crypto_kzg_fr_from_digest(digest, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `digest` | input | 32 big-endian bytes |
| `result` | output | 32-byte `FrElement` at an eight-byte-aligned address |

### Returns

`CRYPTO_OK` (0) for every digest, including values at or above the scalar modulus. Success initializes all 32 result bytes.

### Caller must

- Provide the full readable digest and writable result buffers. Keep the result disjoint from the digest, stack, code, and constants. Keep the digest outside the writable stack frame.

### Function does

- Decodes the digest as a big-endian integer and calls the linked `crypto_kzg_fr_mul` with that integer and the scalar field's Montgomery radix squared.

### Function never

- Changes the digest, writes outside the result and its stack, or makes OS calls.

### Limits

- Reserve 136 writable bytes below the x86-64 stack pointer and a separate eight-byte readable return slot. Reserve 128 writable stack bytes on ARM64 and 224 on RISC-V. These bounds include the multiplication call.

### Reference

- [Pinned EthLib Fr and hashToBlsField](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Fr.lean).
- [Digest conversion and inverse-radix decode](../../lean/Reference/KzgFrFromDigest.lean).

### Proofs

- [equal](../../tests/runner/lean/ExpectedKzgFrFromDigest.lean) proves the zero status, canonical Montgomery bytes, and agreement with `Fr.ofNat` after `FrInverse.decode`. For a SHA-256 digest, the decoded field element is EthLib's `Fr.hashToBlsField` of the hashed message. The paired instruction and address traces use the original caller states and memory schedules.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fr_from_digest`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `digest`, `result`.

## Function `crypto_kzg_fr_from_u64`

Converts an unsigned 64-bit integer to the canonical Montgomery representation of `Fr.ofNat`.

### Signature

```
crypto_kzg_fr_from_u64(value, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `value` | input | Eight little-endian bytes at an eight-byte-aligned address |
| `result` | output | 32-byte `FrElement` at an eight-byte-aligned address |

### Returns

`CRYPTO_OK` (0) for every input value. Success initializes all 32 output bytes.

### Caller must

- Provide the full readable input and writable result buffers. Keep the result disjoint from the input, stack, code, and constants. Keep the input outside the writable stack frame.

### Function does

- Calls the linked `crypto_kzg_fr_mul` with the zero-extended input and the scalar field's Montgomery radix squared.

### Function never

- Changes the input, writes outside the result and its stack, or makes OS calls.

### Limits

- Reserve 136 writable bytes below the x86-64 stack pointer and a separate eight-byte readable return slot. Reserve 128 writable stack bytes on ARM64 and 224 on RISC-V. These bounds include the multiplication call.

### Reference

- [Pinned EthLib Fr](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Fr.lean).
- [Montgomery encoding and inverse-radix decode](../../lean/Reference/KzgFrFromU64.lean).

### Proofs

- [equal](../../tests/runner/lean/ExpectedKzgFrFromU64.lean) proves the success status, canonical output, and agreement with `Fr.ofNat` after the actual `FrInverse.decode`. The instruction and address trace is independent of the input contents. The proof uses the original caller state and memory schedule.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fr_from_u64`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `value`, `result`.

## Function `crypto_kzg_fr_canonical`

Writes the canonical field representative as a 32-byte little-endian scalar.

### Signature

```
crypto_kzg_fr_canonical(a, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | Four little-endian 64-bit limbs representing an unsigned integer from 0 through 2^256 − 1 in Montgomery form |
| `result` | output | [`Scalar`](bls12-381.md#type-scalar) |

### Returns

- `CRYPTO_OK` as an unsigned 64-bit status.

### Caller must

- Provide a readable 32-byte input and a disjoint writable 32-byte result, both aligned to eight bytes.
- Keep both buffers outside the stack footprint. Keep the result disjoint from executable code and the modulus and Montgomery inverse table.
- Provide aligned stack and valid return linkage under the core ABI. The loader supplies the exact connected code and constant table. On RV64 the loader also supplies both executable return fetch suffixes.
- Grant the required permissions on the code, buffers, constants, stack, and return linkage. The caller can retain permissions on unrelated memory.

### Function does

- Calls the qualified `crypto_kzg_fr_mul` with the input as its left operand and the ordinary integer 1 as its right operand.
- Returns the canonical integer below r as four little-endian limbs. The result is the value of the decoded EthLib field element.

### Function never

- Bases a branch or memory address on the input value.
- Writes outside the result and the call’s private stack.
- Makes an OS call.

### Confidentiality

The input value is secret. Argument addresses, the stack address and the return linkage are public. Paired executions have the same architectural instruction and memory access traces and the same modeled cost for any shared public profile.

### Reference

The reference encodes `Fr.val (FrInverse.decode a)` as 32 little-endian bytes. The decode maps the unsigned word x to x × (2^256)^−1 mod r. The function accepts the full unsigned 256-bit range. [Lean reference](../../lean/Reference/KzgFrCanonical.lean), [EthLib at 784bccaf](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Fr.lean)

### Proofs

- `equal` covers the output, status, ABI frame, scoped memory effects, paired traces and cost, and the actual linked Fr multiplication call. ARM64 also has an FPCR frame theorem. RV64 follows both linked images in Sail and preserves the system registers. [Typed expected statement](../../tests/runner/lean/ExpectedKzgFrCanonical.lean), [ARM64 theorem](../../lean/Proofs/KzgFrCanonical/ARMEqual.lean), [x86-64 theorem](../../lean/Proofs/KzgFrCanonical/X86Equal.lean), [RV64 theorem](../../lean/Proofs/KzgFrCanonical/RISCVEqual.lean)

### Limits

- Maximum stack use across the wrapper and nested call is 144 bytes on x86-64 including the caller return address, 128 bytes on ARM64 and 224 bytes on RV64.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fr_canonical`.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `a`, `result`.

## Function `crypto_kzg_fr_to_bytes`

Writes the pinned EthLib scalar encoding in 32 big-endian bytes.

### Signature

```
crypto_kzg_fr_to_bytes(a, bytes) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | 32 little-endian bytes representing an unsigned 256-bit integer |
| `bytes` | output | `KzgFieldElement` |

### Returns

- `CRYPTO_OK` as a full 64-bit register value.

### Caller must

- Lend eight-byte-aligned readable input and a disjoint writable 32-byte output.
- Lend a separate, readable and writable stack with platform ABI alignment.
- Keep writable storage disjoint from linked code, constants, and the incoming x86-64 return slot.

### Function does

- Calls `crypto_kzg_fr_canonical` to decode the input by the inverse Montgomery radix modulo the Fr modulus.
- Writes exactly the bytes from EthLib `Fr.toBytesBE` of the decoded scalar, including for noncanonical inputs.
- Preserves the input. The instruction and memory address traces depend only on public placement and return linkage.

### Function never

- Writes outside the output and private stack.
- Makes an OS call.

### Limits

- Peak writable stack is 232 bytes on x86-64, 256 bytes on ARM64, and 368 bytes on RV64. The incoming x86-64 return slot adds eight readable bytes.

### Reference

- [Pinned EthLib Fr encoding](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Fr.lean)
- [Lean reference and byte layout](../../lean/Reference/KzgFrToBytes.lean)
### Proofs

- `equal` checks the bytes, full status, call frame, and paired public traces for the linked serializer and both scalar callees. RV64 checks scheduled Sail execution and CPU and system register agreement. [Pinned typed statement](../../tests/runner/lean/ExpectedKzgFrToBytes.lean)

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fr_to_bytes`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `a`, `bytes`.

## Function `crypto_kzg_roots_of_unity`

Writes the powers of the primitive root for a power-of-two order.

### Signature

```
crypto_kzg_roots_of_unity(order, roots) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `order` | input | Readable buffer holding one little-endian u64 |
| `roots` | output | Buffer for `order` consecutive `FrElement` values |

### Returns

- Status `0` in the full native return register after writing every element.

### Caller must

- Supply a power of two from 2 through 2^32 in the eight-byte-aligned input buffer.
- Lend an eight-byte-aligned, readable and writable table of `32 * order` bytes.
- Keep the table disjoint from the input, stack, linked code and constants.
- Lend a readable and writable ABI-aligned stack disjoint from the input, linked code and constants.
- Load the linked executable code and readable constants at the checked relative addresses, with the roots entry aligned to eight bytes on each ISA.
- On ARM64, supply a running AArch64 core and a four-byte-aligned return address. On RISC-V, use RV64GC LP64D with the checked Sail RAM and system configuration and a two-byte-aligned return address. On x86-64, supply a running x86-64 core with canonical code and borrowed addresses, a readable return slot containing a canonical address, and the integer and SSE2 instructions used by the linked body.

### Function does

- Computes w = 7^((r - 1) / order), where r is the BLS12-381 scalar modulus.
- Writes 1, w, ..., w^(order - 1) in ascending order as canonical Montgomery residues.

### Function never

- Writes outside the table and its own stack.
- Makes an OS call.

### Effects

- Borrows the order buffer, linked code and constants for reading.
- Borrows the table and working stack exclusively for the duration of the call.

### Confidentiality

- The order, order buffer address, table address, stack placement and return linkage are public. With those fixed, paired native executions have the same instruction and address observations and cost for the same public cost profile, including when the old table, stack contents and private register values differ.

### Limits

- Including calls, stack use is at most 336 bytes on x86-64, 368 bytes on ARM64 and 480 bytes on RISC-V. The x86-64 figure includes the return address.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_roots_of_unity`, local to its object.
- Convention: Core ABI for the selected ISA.
- Argument order: `order`, `roots`.

### Reference

- The pinned EthLib `computeRootsOfUnity` uses `computePowers` to generate the table. [Lean reference](../../lean/Reference/KzgRootsOfUnity.lean)

### Proofs

- `equal` covers the linked ARM64, x86-64 and RISC-V profiles, including the six ARM64 and x86-64 SHA variants. It proves the full return status and ABI frame, scoped memory effects and paired observations. ARM64 includes the FPCR frame and RISC-V uses the imported Sail model. For every index, the written value is canonical, matches the reference Montgomery bytes and decodes to the corresponding EthLib root. [Typed statement](../../tests/runner/lean/ExpectedKzgRootsOfUnity.lean)

- The event bounds for order `n` are `300 + ARM64 FrPow.stepBound + 227 * (n - 1)` on ARM64 and `initialBound + 1000 * (n - 1) + 20` on x86-64 and RISC-V. Their initial bounds are `130 + FrFromU64.stepBound + FrPow.stepBound` and `250 + FrFromU64.stepBound + FrPow.serialBound`, respectively. [ARM64](../../lean/Proofs/KzgRootsOfUnity/Qualified/ARMEqual.lean) · [x86-64](../../lean/Proofs/KzgRootsOfUnity/Qualified/X86Equal.lean) · [RISC-V](../../lean/Proofs/KzgRootsOfUnity/Qualified/RISCVEqual.lean)

## Function `crypto_kzg_bit_reversal`

Permutes an array in place by reversing the bits of each index.

### Signature

```
crypto_kzg_bit_reversal(array, n, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `array` | State | Contiguous byte storage for `n` entries of `size` bytes |
| `n` | Input | 8-byte little-endian order |
| `size` | Input | 8-byte little-endian entry stride |

### Returns

- `0` on completion, including an empty byte extent.

### Caller must

- Supply `n` and `size` in readable, 8-byte-aligned buffers. They may overlap each other.
- Set `n` to a power of two from 2 through 2^63 and `size` to a multiple of 16, including zero.
- Provide `n × size` readable and writable bytes starting at an 8-byte-aligned `array` address for a nonempty extent. Calculate the product and verify the address range without wraparound.
- Keep the writable state and callee stack disjoint from the two inputs, code, and each other.
- Hold the state exclusively. Keep the two inputs readable and the linked instruction region executable throughout the call. Preserve the ISA’s stack alignment and return linkage.
- Treat addresses, order, stride and return address as public. Use the permuted state under the same disclosure policy as the input state.

### Function does

- Writes each destination entry from the original entry at the reversed `log2 n`-bit index.
- Returns status zero in the full 64-bit integer result register.
- Preserves the nonvolatile register state required by the core ABI.

### Function never

- Accesses `array` when `size` is zero.
- Writes outside the state and its own stack.
- Reads private entry contents to choose a branch or memory address.
- Retains arguments, calls other functions, or makes an OS call.

### Limits

- x86-64 uses 56 bytes below the entry stack pointer and reads the 8-byte return link. ARM64 and RV64 use no stack.
- The scalar FFT passes its count pointer through and reads the 32-byte stride from a linked constant. The G1 FFT reserves 16 additional bytes in its frame for the order buffer on all three ISAs.
- With B = log2(n) and D = size in bytes, the ARM64 instruction bound is 8 + n × (12 + 6 × (D / 16)).
- The x86-64 instruction bound is 25 + n × (17 + 8 × B + 8 × (D / 8)).
- The RV64 instruction bound is 11 + 4 × B + n × (12 + 7 × B + 8 × (D / 8)). The linked code extent includes two executable bytes after the compressed return for Sail instruction fetch.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_bit_reversal`, local to the BLS12-381 object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `array`, `n`, `size`.

### Reference

- [EthLib bitReversalPermutation at 784bccaf](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/BitReversal.lean).
- [Index and array equivalence proof](../../lean/Proofs/KzgBitReversal/EthLib.lean).
### Proofs

- [ARM64 equal](../../lean/Proofs/KzgBitReversal/ARM64Equal.lean), [x86-64 equal](../../lean/Proofs/KzgBitReversal/X86Equal.lean), and [RV64 Sail equal](../../lean/Proofs/KzgBitReversal/RISCV64Equal.lean).
- [Typed qualification statements](../../tests/runner/lean/ExpectedKzgBitReversal.lean).
- [Native ABI, guard and production KZG checks](../../tests/runner/test_kzg_bit_reversal_native.py).

## Function `crypto_kzg_batch_inverse`

Inverts an array of public scalar field elements. Each zero input maps to zero.

### Signature

```
crypto_kzg_batch_inverse(in, n, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `in` | input | `n` canonical 32-byte Montgomery `FrElement` values |
| `n` | input | Pointer to a little-endian u64 count |
| `out` | output | Space for `n` consecutive `FrElement` values |

### Caller must

- Provide readable input and count buffers and a readable, writable output buffer for the temporary products and final results. Keep the output disjoint from the inputs, stack, code and constants.
- Keep the inputs stable and reserve the output and stack for exclusive access throughout the call.
- Align the buffers to eight bytes on all three ISAs. All lengths and addresses must fit without wrapping.
- Treat the count, pointers and field elements as public. The code branches on zero elements.

### Function does

- Store the product of the preceding nonzero elements in each output slot. Invert the total product once, then walk the array backwards to produce the inverses.
- Return status zero, including when the count is zero. An empty batch touches neither array.

### Function never

- Writes outside the output buffer and its own stack.
- Makes an OS call or keeps a pointer after return.

### Limits

The stack limit including callees is 336 bytes on x86-64 including the incoming return slot, 352 bytes on ARM64 and 464 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_batch_inverse`, local to its object.
- Convention: the core ABI for each ISA in section 6 of ARCHITECTURE.md. Return the status in the integer return register.
- Argument order: `in`, `n`, `out`.

### Reference

[The Lean reference](../../lean/Reference/KzgBatchInverse.lean) converts the input residues, applies EthLib `Fr.batchInverse` at `784bccaf1632af158cbe8fd7c056137cfd6c47b8` and encodes the results as Montgomery residues.

### Proofs

The [equal declarations](../../lean/Proofs/KzgBatchInverseEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgBatchInverse.lean) cover seven targets and six accelerated profiles. The [linked image check](../../tests/runner/check_kzg_batch_inverse_linked_images.py) binds the wrapper, field routines, Montgomery one and the two RISC-V fetch bytes after the return. The loader must preserve these bytes and relative addresses.

For a batch of `n` elements, the modeled instruction bounds including callees are `117603 + 741 * n` on ARM64, `160455 + 948 * n` on x86-64 and `222920 + 1305 * n` on RISC-V.

## Function `crypto_kzg_blob_to_poly`

Reads count field elements of 32 big-endian bytes (`bytesToBlsFields`, `blobToPolynomial`).

### Signature

```
crypto_kzg_blob_to_poly(bytes, count, poly) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | count `KzgFieldElement` values |
| `count` | input | aligned 8-byte little-endian unsigned count |
| `poly` | output | count `FrElement` values |

### Returns

- `CRYPTO_OK` (0). `poly` holds the values.
- `CRYPTO_INVALID_ENCODING` (10). A value is r or more. Earlier decoded values are written. The failing slot and all following slots stay unchanged.

### Caller must

- Lend eight readable bytes at an 8-byte-aligned count address for every call. The count load reads those eight bytes once.
- Lend a readable input extent and writable output extent of `32 * count` bytes each. Both extents fit in the address space. Align the output base to eight bytes. The input uses byte loads and needs no additional alignment. The initial output bytes are arbitrary.
- Keep the output extent disjoint from the input array, count word, executable images, constants and callee stack. Keep the stack disjoint from the other loans.
- Supply a readable and writable stack of the stated transitive size. Align the incoming stack pointer as specified by the core ABI. On x86-64 the incoming return address occupies a separate readable 8-byte slot. ARM64 and RV64 require aligned return links in their link registers.
- The loader supplies executable wrapper and callee images and readable modulus and radix tables. Their 64-bit data words are 8-byte aligned.
- Treat the count, input encodings and addresses as public.

### Function does

- Decodes the input encodings in order with `crypto_kzg_fr_from_bytes`, stopping at the first encoding at least as large as the scalar modulus.
- Writes each decoded scalar in canonical Montgomery form.

### Function never

- Writes outside the accepted prefix of `poly` and its transitive stack, or changes the count word or input array.
- Makes an OS call.
- Accesses either array when `count` is zero.

### Limits

- The wrapper uses 64 stack bytes on x86-64 including the incoming return address, 96 on ARM64, and 112 on RISC-V.
- The full nested footprint is 2576 bytes on x86-64 including the incoming return address, 2736 on ARM64, and 2880 on RISC-V.
- Peak transitive writable stack: 200 bytes on x86-64, plus the shared incoming return slot, 224 bytes on ARM64, and 336 bytes on RV64.
- Instruction bounds for count `n` are `276*n + 21` on ARM64, `512*n + 22` on x86-64, and `2048*n + 36` on RV64.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_blob_to_poly`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `bytes`, `count`, `poly`.
- The ABI passes the count address in `x1` on ARM64, `rsi` on x86-64 and `a1` on RV64. Status returns in `x0`, `rax` and `a0`, respectively.

### Reference

- The reference uses `EthLib.Cryptography.Kzg.bytesToBlsFields` from `ethereum/EthLib` at revision `784bccaf1632af158cbe8fd7c056137cfd6c47b8`. The proof connects the first invalid index and every accepted canonical Montgomery output to that parser. [Lean reference adapter](../../lean/Reference/KzgBlobToPoly.lean)

### Proofs

- [First-invalid reference bridge](../../lean/Proofs/KzgBlobToPoly/ReferencePrefix.lean).
- Linked equality statements for [ARM64](../../lean/Proofs/KzgBlobToPoly/ARMEqual.lean), [x86-64](../../lean/Proofs/KzgBlobToPoly/X86Equal.lean), and [RV64](../../lean/Proofs/KzgBlobToPoly/RISCVEqual.lean).

## Function `crypto_kzg_validate_g1`

Reads a commitment or a proof as a point of G1 (`validateKzgG1Point`).

### Signature

```
crypto_kzg_validate_g1(bytes, point) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | 48 raw bytes in the [`KzgCommitment` layout](#type-kzgcommitment), with no validity precondition |
| `point` | output | [`G1Point`](bls12-381.md#type-g1point) |

### Returns

- `CRYPTO_OK`: `point` holds the point.
- `CRYPTO_INVALID_PUBLIC_KEY`: the bytes break the rule of `KzgCommitment`. Nothing is written.

### Caller must

- Provide 48 readable input bytes and 144 writable point bytes. Both buffers start at multiples of 8.
- Keep the point and writable stack regions disjoint from the input, linked code and linked constants.
- Keep the point region disjoint from the writable stack and keep the input stable for the call.

### Function does

- Writes the native Montgomery Jacobian point `(one, one, zero)` and returns `CRYPTO_OK` for 0xC0 followed by 47 zero bytes.
- Delegates the other encodings to `crypto_bls_key_validate_point`, preserving its status and point result.
- Treats all 48 input bytes as public. The caller treats the invocation and returned validity status as public.

### Function never

- Reads outside the input, linked constants and stack.
- Writes outside the point and stack.
- Writes any point byte on failure.
- Makes an OS call.

### Limits

- The wrapper uses 64 stack bytes on x86-64 including the incoming return address, 96 on ARM64, and 112 on RISC-V.
- The full nested footprint is 2576 bytes on x86-64 including the incoming return address, 2736 on ARM64, and 2880 on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_validate_g1`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `bytes`, `point`.

### Reference

- [EthLib `validateKzgG1Point`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Core.lean#L49).
- [Core layout adapter](../../lean/Reference/KzgValidateG1.lean).

### Test vectors

- The KZG and BLS official and generated production vectors exercise commitment and proof validation through their enclosing operations.
- [Direct native vectors](../../tests/runner/test_kzg_validate_g1_native.py) cover accepted infinity, finite subgroup points of either sign, invalid encodings, rejection rollback and stack and ABI preservation.

### Proofs

| ID | Statement |
|---|---|
| `equal` | [Expected Lean statement](../../tests/runner/lean/ExpectedKzgValidateG1.lean) for the linked baseline and accelerated profiles across supported platforms. |

The proof covers all 48-byte inputs, the full output and failure rollback, the core ABI, and paired cost and memory-access traces for equal public inputs under protected interleaving.

## Function `crypto_kzg_challenge`

Computes EthLib's Fiat–Shamir challenge for a blob and commitment and encodes it as a little-endian Montgomery field element.

### Signature

```
crypto_kzg_challenge(blob, commitment, work, result) -> u64
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `blob` | input | 131072 readable bytes of `Blob` |
| `commitment` | input | 48 readable bytes of `KzgCommitment` |
| `work` | scratch | u64 accessible capacity followed by workspace |
| `result` | output | 32 writable bytes of `FrElement` |

### Caller must

- Align all four pointers to 8 bytes and provide nonwrapping accessible regions for both inputs, the result, and the full workspace. The capacity word is little-endian, gives the accessible bytes starting at `work`, and is at least 8. The read-only inputs may overlap.
- Keep the workspace, result, and writable stack mutually disjoint and apart from both input regions and the linked code and literals. Keep the x86-64 incoming return slot readable and disjoint from writable buffers.
- Provide readable linked literals and executable helper instructions at their linked addresses, including the SHA-256 implementation selected by the profile and the digest-to-field helper.
- Use secret-safe preparation and consumption when the invocation processes confidential data. The buffer addresses, capacity, stack address, return linkage and status are public. Treat copied input bytes and the intermediate digest in the workspace as confidential wherever the inputs are confidential, and manage its lifetime accordingly.

### Function does

- Returns 1 when the capacity is below 131240. The workspace and result retain their incoming bytes.
- Otherwise writes an internal ByteList header at `work + 8` with capacity 131200, offset 24, and length 131152. Writes the transcript at `work + 32`, using the fixed domain `FSBLOBVERIFY_V1_`, the 16-byte big-endian encoding of 4096, the blob, and the commitment, in that order.
- Writes the linked SHA-256 digest at `work + 131208`. Writes the 32-byte Montgomery encoding of EthLib's `computeChallenge` to `result` and returns 0.

### Function never

- Modifies the workspace capacity, the 24 bytes between the transcript and digest, or workspace bytes at offsets 131240 and above.
- Modifies the input buffers or writes outside the declared output, workspace and writable stack.
- Makes an OS call.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_challenge`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). Pointer arguments follow signature order and the status occupies the full integer result register.

| Core ABI | Blob | Commitment | Workspace | Result | Status |
|---|---|---|---|---|---|
| ARM64 | `x0` | `x1` | `x2` | `x3` | `x0` |
| x86-64 | `rdi` | `rsi` | `rdx` | `rcx` | `rax` |
| RV64 | `a0` | `a1` | `a2` | `a3` | `a0` |

Provide a writable stack below the incoming stack pointer, with a separate readable incoming return address on x86-64. The challenge uses 512 writable bytes on ARM64, 224 with FEAT_SHA256, 568 on x86-64, 200 with SHA-NI, and 592 on RV64. ARM64 and RV64 require 16-byte stack alignment. The incoming x86-64 stack pointer is 8 modulo 16 after the call pushes its return address.

On RV64, place the linked image and the caller's regions in regular RAM accessible in the modeled machine configuration, with executable instruction-fetch bytes present through the linked fetch suffix. Use the SHA-accelerated profile only on hardware with its required instruction extensions.

### Reference

- [Pinned EthLib challenge and Montgomery encoding](../../lean/Reference/KzgChallenge.lean).

### Proofs

The `equal` claim covers both status codes, the result location, return linkage, preserved registers, allowed memory accesses and public execution traces. The [expected statement](../../tests/runner/lean/ExpectedKzgChallenge.lean) checks the challenge against pinned EthLib and requires the result to remain unchanged on a short call. The [linked profiles](../../lean/Models/KzgChallengeProfiles.lean) describe the exact wrapper and callee locations. Each accelerated profile requires the matching SHA-256 proof before it qualifies.

## Function `crypto_kzg_g1_lincomb`

Computes the linear combination of n Jacobian points using the eight-bit windows of EthLib's `g1LincombPoints`. This private interface revision passes the count by address, declares scratch capacity and puts the output last.

### Signature

```
crypto_kzg_g1_lincomb(points, scalars, n, work, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `points` | input | n consecutive 144-byte [G1Point](bls12-381.md#type-g1point) values |
| `scalars` | input | n consecutive 32-byte `FrElement` values |
| `n` | input | little-endian u64 |
| `work` | scratch | total size in the first eight bytes, then arbitrary bytes |
| `result` | output | one 144-byte [G1Point](bls12-381.md#type-g1point) |

### Returns

- Status 0 returns the sum in `result`.
- Status 1 (`BUFFER_TOO_SMALL`) reports less than 37160 + 32 n bytes of scratch. Discard the output and scratch on failure.

### Caller must

- Provide independently accessible, 8-byte-aligned regions of the stated sizes without address wraparound. The scratch header must fit and describe the accessible size. Lend each writable region exclusively and apart from all other arguments, code, constants and stack. Read-only arguments may overlap.
- Supply canonical Montgomery field elements and canonical Jacobian coordinates on E1. A zero Z denotes infinity. The two input spans have fixed extents determined by the separate count.
- Supply the linked code and constants, ABI stack, return linkage and target features for the selected build. Keep the stack, including the x86-64 return slot, apart from the buffers and image.

### Function does

- Checks capacity and converts each scalar to its ordinary little-endian value. Returns the point at infinity for empty input or all-zero scalars.
- Visits windows from the highest nonzero byte down. It adds each point to the bucket for its nonzero digit, visits buckets 255 through 1 to accumulate running and partial sums, and adds the partial sum to the accumulator. It doubles the accumulator eight times between consecutive windows.
- Uses bucket zero as a separate destination for each group addition. The other 255 buckets and the two running sums account for the remaining 257 point slots.

### Function never

- Writes outside scratch, result and private stack, keeps a borrowed pointer after return, calls the OS or invokes callbacks.
- Uses secret point coordinates or initial temporary contents to select a branch, call or address.

### Confidentiality

- Scalars, count, capacity, addresses, stack layout, return linkage and build profile are public. Use this routine only for public scalars. The caller protects point coordinates, scratch and stack residues and controls invocation timing and disclosure of the sum.

### Limits

- Stack including callees and the incoming x86-64 return slot is bounded by 1488 bytes on x86-64, 1520 bytes on ARM64 and 1616 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_g1_lincomb`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `points`, `scalars`, `n`, `work`, `result`.

### Reference

[Lean reference](../../lean/Reference/KzgG1Lincomb.lean) using [EthLib g1LincombPoints](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Core.lean).

### Proofs

The [equal declarations](../../lean/Proofs/KzgG1LincombEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgG1Lincomb.lean) cover all seven targets and six accelerated profiles. The [artifact check](../../tests/runner/check_kzg_g1_lincomb_linked_images.py) binds the wrapper, both infinity loads, six calls and transitive child images. The loader preserves the images, constants and RISC-V fetch suffix. The external caller establishes the entry conditions above.

For n points, the instruction bound is (1 + 33n + 32 × (n + 776)) × (P + 256) + 49. P includes scalar conversion and point addition. It is 27,786 on x86-64, 12,471 on ARM64 and 23,803 on RISC-V.

## Function `crypto_kzg_domain`

Writes the 4096-th roots of unity in the order returned by EthLib's `rootsOfUnityBrp 4096`.

### Signature

```
crypto_kzg_domain(domain) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `domain` | output | 4096 `FrElement` values |

### Returns

- `0` when the complete table is available.

### Caller must

- Lend an eight-byte-aligned, readable and writable table of 131,072 bytes.
- Keep the table disjoint from the stack, linked code and constants.
- Lend ABI-aligned, readable and writable stack. Keep the incoming x86-64 return slot readable.
- Keep the linked code, fixed order and stride buffers, and child constants readable and protected for the duration of the call.

### Function does

- Generate the roots in exponent order with `crypto_kzg_roots_of_unity` and reorder the table in place with `crypto_kzg_bit_reversal`.
- Write a canonical 32-byte little-endian Montgomery residue for every result.
- Return full-width status `0`.

### Function never

- Write outside the table and the stack used by this call.
- Use the initial contents of the table to compute a result.
- Make an OS call.

### Confidentiality

The output, argument address, linked addresses, stack placement and return linkage are public.

### Limits

- Nested stack below the entry pointer spans at most 392 bytes on x86-64, 464 bytes on ARM64, and 592 bytes on RV64.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_domain`, local to the BLS12-381 object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `domain`.

### Reference

- [Lean reference](../../lean/Reference/KzgDomain.lean) encodes each value from the pinned [EthLib implementation](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Polynomials.lean).
- [Lean reference bridge](../../lean/Proofs/KzgDomain/Qualified/EthLib.lean) proves canonical encoding and decoding to each upstream table entry.

### Test vectors

- The [Lean vector generator](../../tests/runner/lean/KzgDomainExpectedVectors.lean) writes the complete upstream table. Its SHA-256 is `2b8bde3b16d8ee05b045e7f764dd3315208bd5dc96c2f4762de4e1ce428bcb1b`.
- The [direct ABI test](../../tests/runner/test_kzg_domain_native.py) checks each linked Linux profile with guard pages and two initial fills.



### Proofs

- [ARM64](../../lean/Proofs/KzgDomain/Qualified/ARMEqual.lean), [x86-64 baseline and SHA](../../lean/Proofs/KzgDomain/Qualified/X86Equal.lean), and [RV64 Sail](../../lean/Proofs/KzgDomain/Qualified/RISCVEqual.lean) verify the linked wrapper and both child calls.
- [Typed claim](../../tests/runner/lean/ExpectedKzgDomain.lean) and [linked image checks](../../tests/runner/check_kzg_domain_linked_images.py) bind the claim to thirteen build profiles.

## Function `crypto_kzg_evaluate`

Computes p(z) from the values of p at the 4096 domain points.

### Signature

```
crypto_kzg_evaluate(z, poly, work, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `z` | input | Public evaluation point, one `FrElement` |
| `poly` | input | 4096 consecutive `FrElement` values in bit-reversed domain order |
| `work` | scratch | 393216 bytes |
| `result` | output | One `FrElement` |

### Returns

- `CRYPTO_OK` (0) with the evaluation in `result`.

### Caller must

- Provide canonical 32-byte Montgomery residues for every input. Keep the inputs readable and stable until return. Align each pointer to eight bytes and provide each full extent without address wraparound.
- Reserve exclusive read and write access to the scratch and output regions. Keep them apart from one another, the inputs, stack, instructions and constants. Before each call, store the scratch size of 393216 as an unsigned little-endian 8-byte word at the start of `work`. The function may overwrite it. All other scratch and output bytes may be arbitrary.
- Supply the core ABI stack, return link and linked program for the selected profile. Keep the stack separate from the arguments, code and constants. Concurrent calls must use separate writable regions and stacks.
- Treat the pointers, profile, `z` and the fixed lengths as public. Batch inversion branches on denominators determined by `z` and the public roots. Protect `poly`, `result` and temporary values in the stack and scratch. Control input preparation, invocation timing and release of the result.

### Function does

- Generate the bit-reversed domain in the first 131072 bytes of `work`. Scan it for the public point `z`. If it matches the point at index i, copy the corresponding polynomial value to `result` and return.
- Otherwise store the differences z − dᵢ in the second third of `work` and their batch inverses in the final third. Accumulate the sum of pᵢ dᵢ / (z − dᵢ) in the scalar field.
- Multiply the sum by (z⁴⁰⁹⁶ − 1) / 4096 and write the canonical Montgomery residue to `result`.

### Function never

- Writes outside `result`, `work` and its stack or retains access after return.
- Chooses branches, call sites or memory addresses from `poly` or previous output and scratch contents.
- Makes an OS call or invokes a callback.

### Limits

The stack limit including callees is 528 bytes on x86-64 including the incoming return slot, 624 bytes on ARM64 and 800 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_evaluate`, local to its object.
- Convention: the core ABI for each ISA in section 6 of ARCHITECTURE.md. Return the unsigned 8-byte status in the integer return register.
- Argument order: `z`, `poly`, `work`, `result`.

### Reference

[The Lean reference](../../lean/Reference/KzgEvaluate.lean) decodes the input residues, calls [EthLib evaluatePolynomialInEvaluationForm at 784bccaf](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Polynomials.lean#L310) and encodes the returned field element. The proof establishes that this call succeeds for the supplied 4096 values.

### Proofs

The [equal declarations](../../lean/Proofs/KzgEvaluateEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgEvaluate.lean) cover seven targets and six accelerated profiles. The [linked image check](../../tests/runner/check_kzg_evaluate_linked_images.py) binds all ten call sites, the six callees, the count literal and the RISC-V fetch suffix. The loader must preserve the checked bytes and relative addresses.

The instruction bounds include the search, both interpolation loops and all callees. They are 6,857,801 on ARM64, 12,077,240 on x86-64 and 15,050,490 on RISC-V.

## Function `crypto_kzg_quotient_in_domain`

Computes the missing quotient evaluation at the domain point `z` when `y = p(z)`. The reference sum also defines the result for every other pair of canonical scalars.

### Signature

```
crypto_kzg_quotient_in_domain(z, poly, y, work, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `z` | input | Public evaluation point, one `FrElement` |
| `poly` | input | 4096 consecutive `FrElement` values in bit-reversed domain order |
| `y` | input | One `FrElement` |
| `work` | scratch | 393216 bytes |
| `result` | output | One `FrElement` |

### Returns

- `CRYPTO_OK` (0) with the sum in `result`.

### Caller must

- Provide canonical 32-byte Montgomery residues for every input. Keep the inputs readable and stable until return. Align each pointer to eight bytes and provide each full extent without address wraparound.
- Reserve exclusive read and write access to the scratch and output regions. Keep them apart from one another, the inputs, stack, instructions and constants. Before each call, store the scratch size of 393216 as an unsigned little-endian 8-byte word at the start of `work`. The function may overwrite it. All other scratch and output bytes may be arbitrary.
- Supply the core ABI stack, return link and linked program for the selected profile. Keep the stack separate from the arguments, code and constants. Concurrent calls must use separate writable regions and stacks.
- Treat the pointers, profile, `z` and the fixed lengths as public. Batch inversion branches on denominators determined by `z` and the public roots. Protect `poly`, `y`, `result` and temporary values in the stack and scratch. Control input preparation, invocation timing and release of the result.

### Function does

- Generate the bit-reversed domain in the first 131072 bytes of `work`. Store each denominator `z * (z - d_i)` in the second third and its batch inverse in the final third.
- Sum `((p_i - y) * d_i) * inverse_i` in the scalar field. A zero denominator maps to a zero inverse, so an entry with `d_i = z` contributes zero.
- Write a canonical Montgomery residue and return zero. All extents are fixed by the interface.

### Function never

- Writes outside `result`, `work` and its stack or retains access after return.
- Chooses branches, call sites or memory addresses from `poly`, `y` or previous output and scratch contents.
- Makes an OS call or invokes a callback.

### Limits

The stack limit including callees is 528 bytes on x86-64 including the incoming return slot, 624 bytes on ARM64 and 768 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_quotient_in_domain`, local to its object.
- Convention: the core ABI for each ISA in section 6 of ARCHITECTURE.md. Return the unsigned 8-byte status in the integer return register.
- Argument order: `z`, `poly`, `y`, `work`, `result`.

### Reference

[The Lean reference](../../lean/Reference/KzgQuotientInDomain.lean) decodes the Montgomery residues, calls [EthLib computeQuotientEvalWithinDomain at 784bccaf](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Core.lean#L122-L148) and encodes the resulting scalar.

### Proofs

The [equal declarations](../../lean/Proofs/KzgQuotientInDomainEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgQuotientInDomain.lean) cover seven targets and six accelerated profiles. The [linked image check](../../tests/runner/check_kzg_quotient_in_domain_linked_images.py) binds all eight call sites, the five callees, the count literal and the RISC-V fetch suffix. The loader must preserve the checked bytes and relative addresses.

The instruction bounds include both loops and all callees. They are 7,530,281 on ARM64, 12,997,538 on x86-64 and 16,563,411 on RISC-V.

## Function `crypto_kzg_proof_impl`

Computes y = p(z) and the proof of it (`computeKzgProofImpl`).

### Signature

```
crypto_kzg_proof_impl(settings, poly, z, work, proof, y) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `settings` | input | `KzgSettings` |
| `poly` | input | 4096 `FrElement` values |
| `z` | input | `FrElement` |
| `work` | scratch | 1310720 bytes |
| `proof` | output | [`G1Point`](bls12-381.md#type-g1point) |
| `y` | output | `FrElement` |

### Caller must

- Supply 4096 canonical field evaluations and a canonical evaluation point in Montgomery form. The first 4096 projective points in `settings` must encode the trusted setup's bit-reversed Lagrange basis with canonical coordinates on the curve.
- Align all six pointers to 8 bytes. The buffers must have the extents above and must not wrap around the address space.
- Keep `work`, `proof` and `y` apart from each other, the inputs, the stack, code and constants. The caller owns the writable buffers exclusively through return. The work buffer has no capacity header.

### Function does

- Computes y with `crypto_kzg_evaluate`.
- Computes q_i = (p_i - y) / (d_i - z), with one batch inversion, or `crypto_kzg_quotient_in_domain` where d_i = z.
- Writes the sum of q_i times Lagrange point i of `settings`, with `crypto_kzg_g1_lincomb`.

### Function never

- Writes more than `work`, `proof` and `y` and its own stack.
- Makes an OS call.

### Limits

- The wrapper uses 64 stack bytes on x86-64 including the incoming return address, 96 on ARM64, and 112 on RISC-V.
- The full nested footprint is 1552 bytes on x86-64 including the incoming return address, 1616 on ARM64, and 1728 on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_proof_impl`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `settings`, `poly`, `z`, `work`, `proof`, `y`.

### Verification

The [reference](../../lean/Reference/KzgProofImpl.lean) uses the pinned EthLib [computeKzgProofImpl](../../lean/Imports/ethlib/EthLib/Cryptography/Kzg/Core.lean). The result ties the projective point to the linear combination and its compressed encoding to the EthLib proof. The field output is the Montgomery encoding of the evaluation. Addresses, the return link, profile, immutable mappings, polynomial and evaluation point are public. The branch for a domain root and the scalar-dependent linear combination both depend on public data.

The instruction bounds including callees are 61,422,875,729 on x86-64, 34,561,094,806 on ARM64 and 74,874,711,353 on RISC-V.

## Function `crypto_kzg_verify_impl`

Writes 1 when e(C - [y], -[1]) e(proof, [s] - [z]) = 1, else 0 (`verifyKzgProofWith`).

### Signature

```
crypto_kzg_verify_impl(s, area, valid) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `s` | input | [`G2Point`](bls12-381.md#type-g2point): [s] |
| `area` | state | 5864 bytes: C and the proof (`G1Point`), z and y (`FrElement`), then the work |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Caller must

- Keep `area` and `valid` apart from each other and from `s`.

### Function does

- Reads C at 0, the proof at 144, z at 288 and y at 320.
- Reads the G2 generator Y coordinate from the constant table and negates it into the first pair with disjoint input and output.
- Builds the pairs (C + (-y) G, -H) and (proof, s + (-z) H), with G and H the generators of G1 and G2, and runs `crypto_bls_pairing_check`.

### Function never

- Writes more than `area` and `valid` and its own stack.
- Makes an OS call.

### Limits

- The wrapper uses 64 stack bytes on x86-64 including the incoming return address, 96 on ARM64, and 112 on RISC-V.
- The full nested footprint is 3760 bytes on x86-64 including the incoming return address, 3952 on ARM64, and 4064 on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_verify_impl`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `s`, `area`, `valid`.

### Reference

The [Lean adapter](../../lean/Reference/KzgVerifyImpl.lean) uses [EthLib verifyKzgProofWith](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Core.lean#L208-L221) on the supplied setup point, commitment, evaluation point, value and proof.

### Proofs

The [equal declarations](../../lean/Proofs/KzgVerifyImplEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgVerifyImplStandard.lean) cover seven targets and six accelerated profiles. The [linked image check](../../tests/runner/check_kzg_verify_impl_linked_images.py) binds the entry from the public verifier, ten calls to eight callees, generator constants and the RISC-V fetch suffix. The loader preserves those bytes, relative addresses and CPU features.

The caller supplies decoded points and field elements, aligned storage and exclusive access to the state, verdict and nested stack. All five logical inputs and their addresses are public. The caller controls preparation, invocation timing and disclosure of the result and work area. The runtime provides the registered borrowing, instruction timing and scheduling conditions, including the RISC-V Sail environment.

The instruction bounds including callees are 80,822,930 on ARM64, 129,737,876 on baseline x86-64, 94,047,158 on x86-64 with ADX and 195,849,860 on RISC-V.

## Type `KzgSettings`

The decoded trusted setup (`TrustedSetup`).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `g1_lagrange_brp` | 4096 [`G1Point`](bls12-381.md#type-g1point) | The Lagrange points, in bit-reversed order |
| 589824 | `g1_monomial` | 4096 [`G1Point`](bls12-381.md#type-g1point) | The monomial points [s^i] |
| 1179648 | `g2_monomial` | 65 [`G2Point`](bls12-381.md#type-g2point) | The monomial points [s^i] of G2 |

### Rules

- 1198368 bytes, at a multiple of 8.
- Only `crypto_kzg_trusted_setup_of_bytes` writes it. It holds no pointer, so it can be copied as one block.

## Type `Blob`

The values of a polynomial at the 4096-th roots of unity, in bit-reversed order.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 32i | `value[i]` | `KzgFieldElement` | p(omega_i) |

### Rules

- 131072 bytes, at a multiple of 8.
- Valid when each value is below r.

## Type `KzgFieldElement`

An element of Fr as 32 bytes (`Bytes32`, `bytesToBlsField`, `blsFieldToBytes`).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `value` | 32 bytes | A big-endian number |

### Rules

- Valid when the number is below r.
- A buffer of its own starts at a multiple of 8.

## Type `KzgCommitment`

A commitment, a compressed point of G1 (`KZGCommitment`).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `point` | 48 bytes | A [`G1Compressed`](bls12-381.md#type-g1compressed) |

### Rules

- Valid when it is 0xC0 followed by 47 zero bytes, the point at infinity, or passes [`crypto_bls_key_validate`](bls-signatures.md#function-crypto_bls_key_validate) (`validateKzgG1Point`).
- A buffer of its own starts at a multiple of 8.

## Type `KzgProof`

A proof, a compressed point of G1 (`KZGProof`).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `point` | 48 bytes | A [`G1Compressed`](bls12-381.md#type-g1compressed) |

### Rules

- Valid under the rule of `KzgCommitment`.
- A buffer of its own starts at a multiple of 8.

## Type `BlobList`

A list of blobs.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Offset of the first blob from the buffer start |
| 16 | `count` | u64 | Number of blobs |

### Rules

- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- The blobs follow each other from `offset`, 131072 bytes each.
- `offset` + 131072 * `count` is at most `size`.

## Type `KzgCommitmentList`

A list of commitments.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Offset of the first commitment from the buffer start |
| 16 | `count` | u64 | Number of commitments |

### Rules

- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- The commitments follow each other from `offset`, 48 bytes each.
- `offset` + 48 * `count` is at most `size`.

## Type `KzgProofList`

A list of proofs.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Offset of the first proof from the buffer start |
| 16 | `count` | u64 | Number of proofs |

### Rules

- The rules of `KzgCommitmentList`, with proofs.

## Type `KzgScratch`

The workspace of a KZG function.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `work` | bytes | Written and read by the function |

### Rules

- The buffer starts at a multiple of 8.
- `size` is at least `CRYPTO_KZG_SCRATCH`, plus `CRYPTO_KZG_SCRATCH_PER_ENTRY` times the entries each function names.

## Type `FrElement`

An element of Fr, in Montgomery form.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 8i | `limb[i]` | u64 | Bits 64i to 64i + 63 of a * 2^256 mod r, for the element a |

### Rules

- 32 bytes, at a multiple of 8.
- The number is below r.

## Constant `CRYPTO_KZG_SCRATCH`

The fixed part of the `size` of a `KzgScratch`.

## Constant `CRYPTO_KZG_SCRATCH_PER_ENTRY`

The part of the `size` of a `KzgScratch` for each entry.

## Constant `CRYPTO_KZG_INVALID_COMMITMENT`

A commitment breaks the rule of `KzgCommitment`.

## Constant `CRYPTO_KZG_INVALID_PROOF`

A proof breaks the rule of `KzgProof`.

## Constant `CRYPTO_KZG_LENGTH_MISMATCH`

Input lists that must have one length do not.

## Constant `CRYPTO_KZG_INVALID_TRUSTED_SETUP`

A list of the trusted setup has the wrong length, or one of its points does not decompress.

## Test vectors

- cryptography-specs v0.3.0, `tests/cryptography/kzg`: the handlers `blob_to_kzg_commitment`, `compute_kzg_proof`, `verify_kzg_proof`, `compute_blob_kzg_proof`, `verify_blob_kzg_proof`, `verify_blob_kzg_proof_batch` and `compute_challenge`
  - File: `tests/cryptography/kzg/SHA256SUMS` at commit `bb6dfe55198243682bc2eaf94611af2dbce1be6f`, SHA-256 `11341d6864faaeec2302c12b1ac5bb215c7757b5fbd6e6e2eb69ff496b19bc71`, which pins each case file.
  - A case whose inputs have the wrong number of bytes is left out: the types here have fixed sizes.
- The trusted setup of every case: `EthLib/Cryptography/Kzg/TrustedSetupData.lean` at the same commit, SHA-256 `ea834a0ed4af25acb32e47a9852a445fd0522b5943bdcbdb8bde8f3fea67b7a5`.
- Generated cases
  - `crypto_kzg_trusted_setup_of_bytes` with each list one point short or long, and with a point that does not decompress in each list.
  - Expected results: `TrustedSetup.ofBytes`, written out in [tests/generator/kzg.py](../../tests/generator/kzg.py).

## Results

<!-- CI generates the tick table for each function here. -->

### `crypto_kzg_trusted_setup_of_bytes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_kzg_blob_to_kzg_commitment`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_compute_kzg_proof`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_kzg_verify_kzg_proof`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_compute_blob_kzg_proof`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_kzg_verify_blob_kzg_proof`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_verify_blob_kzg_proof_batch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_compute_challenge`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fr_mul`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fr_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fr_sub`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fr_neg`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fr_pow`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fr_inverse`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fr_from_bytes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fr_from_digest`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fr_from_u64`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fr_canonical`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fr_to_bytes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_roots_of_unity`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_bit_reversal`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_batch_inverse`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_blob_to_poly`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_validate_g1`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_challenge`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_g1_lincomb`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_kzg_domain`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_evaluate`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_quotient_in_domain`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_proof_impl`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_verify_impl`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
