# KZG cells

Proofs of cells.

## Contents

### Functions

- [`crypto_kzg_compute_cells`](#function-crypto_kzg_compute_cells): extends a blob and cuts it into cells.
- [`crypto_kzg_compute_cells_and_kzg_proofs`](#function-crypto_kzg_compute_cells_and_kzg_proofs): extends a blob, and proves each cell.
- [`crypto_kzg_verify_cell_kzg_proof_batch`](#function-crypto_kzg_verify_cell_kzg_proof_batch): checks cells against their commitments.
- [`crypto_kzg_recover_cells_and_kzg_proofs`](#function-crypto_kzg_recover_cells_and_kzg_proofs): recovers all cells and proofs from half of the cells.
- [`crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge`](#function-crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge): computes the challenge of the cell check.
- [`crypto_kzg_fft`](#function-crypto_kzg_fft): computes an FFT over Fr.
- [`crypto_kzg_shift_vals`](#function-crypto_kzg_shift_vals): multiplies values by the powers of a factor.
- [`crypto_kzg_coset_fft`](#function-crypto_kzg_coset_fft): computes an FFT over a coset.
- [`crypto_kzg_eval_to_coeff`](#function-crypto_kzg_eval_to_coeff): converts a blob polynomial to coefficients.
- [`crypto_kzg_extended_cells`](#function-crypto_kzg_extended_cells): writes the cells of a polynomial.
- [`crypto_kzg_g1_fft`](#function-crypto_kzg_g1_fft): computes an FFT over G1.
- [`crypto_kzg_fk20`](#function-crypto_kzg_fk20): computes the cells and proofs of a polynomial.
- [`crypto_kzg_cell_challenge`](#function-crypto_kzg_cell_challenge): computes the challenge of the cell check.
- [`crypto_kzg_check_cell_indices`](#function-crypto_kzg_check_cell_indices): checks cell indices.
- [`crypto_kzg_interpolate`](#function-crypto_kzg_interpolate): interpolates the values of a cell.

### Types

- [`Cell`](#type-cell): 64 values of an extended blob.
- [`Cells`](#type-cells): the 128 cells of an extended blob.
- [`CellProofs`](#type-cellproofs): the 128 proofs of an extended blob.
- [`CellList`](#type-celllist): a list of cells.
- [`CellIndexList`](#type-cellindexlist): a list of cell indices.
- [`CommitmentIndexList`](#type-commitmentindexlist): a list of commitment indices.
- [`CellChallengeRequest`](#type-cellchallengerequest): the inputs of the cell challenge.

### Constants

- [`CRYPTO_KZG_CELL_INDEX`](#constant-crypto_kzg_cell_index): a cell index is 128 or more.
- [`CRYPTO_KZG_COMMITMENT_INDEX`](#constant-crypto_kzg_commitment_index): a commitment index names no commitment.
- [`CRYPTO_KZG_INDICES_NOT_ASCENDING`](#constant-crypto_kzg_indices_not_ascending): cell indices are not strictly ascending.
- [`CRYPTO_KZG_NOT_ENOUGH_CELLS`](#constant-crypto_kzg_not_enough_cells): fewer than 64 cells.
- [`CRYPTO_KZG_TOO_MANY_CELLS`](#constant-crypto_kzg_too_many_cells): more than 128 cells.

## Spec

- Document: [cryptography-specs v0.3.0](https://github.com/ethereum/cryptography-specs/tree/bb6dfe55198243682bc2eaf94611af2dbce1be6f/EthLib/Cryptography/Kzg), commit `bb6dfe55198243682bc2eaf94611af2dbce1be6f`.
- Section: `Cells.lean` and `Recovery.lean`, with `Fft.lean` and `Polynomials.lean`, and `Exports/Kzg.lean` (`computeVerifyCellKzgProofBatchChallengeExport`).
- EIP-7594 adds these functions at the Fusaka fork. The blob functions, the trusted setup and the types they share are in [kzg.md](kzg.md).
- The extended blob holds the values of the polynomial p of a blob at the 8192-th roots of unity, in bit-reversed order. Cell i holds values 64 i to 64 i + 63: the values on the coset h_i G, with G the subgroup of order 64 and h_i entry 64 i of the bit-reversed domain.
- The proof of cell i is [q_i(s)], with q_i the quotient of p by X^64 - h_i^64.

## Function `crypto_kzg_compute_cells`

Extends a blob and writes its 128 cells (`computeCells`).

### Signature

```
crypto_kzg_compute_cells(blob, scratch, cells) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `blob` | input | [`Blob`](kzg.md#type-blob) |
| `scratch` | scratch | [`KzgScratch`](kzg.md#type-kzgscratch) |
| `cells` | output | `Cells` |

### Returns

- `CRYPTO_OK`: `cells` holds the cells.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` bytes. The cells are unchanged.
- `CRYPTO_INVALID_ENCODING`: a field element of the blob is r or more. The cells are unchanged.

### Caller must

- Provide at least eight scratch bytes. Set the `size` field to the independently established accessible byte count. Align scratch and cells to eight bytes.
- Keep `scratch` and `cells` apart from each other and from `blob`. Keep writable regions apart from the stack, code and constants.
- Treat the blob, capacity, addresses, return link and target profile as public.

### Function does

- Checks `scratch` first, then the blob.
- Takes the coefficients of p by an inverse FFT of the bit-reversed values (`polynomialEvalToCoeff`).
- Pads them with zeros to 8192, takes the FFT over the 8192-th roots of unity, and puts the values in bit-reversed order (`extendedEvaluations`).
- Writes cell i as values 64 i to 64 i + 63, 32 big-endian bytes each (`cellsOfExtendedEvaluations`).

### Function never

- Depends on the initial contents of cells, stack or scratch beyond its size header.
- Writes more than `scratch`, `cells` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 480 bytes on x86-64 (return address included), 576 bytes on ARM64, 736 bytes on RISC-V, callees included.
- Instruction bounds including callees are 259379004 on x86-64, 205674635 on ARM64 and 386625967 on RISC-V.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_compute_cells` (`_crypto_kzg_compute_cells` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `blob`, `scratch`, `cells`.

### Reference

The [Lean reference](../../lean/Reference/KzgComputeCells.lean) checks the 2097152-byte capacity requirement before calling EthLib’s [computeCells](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Cells.lean#L145-L151).

### Proofs

The [equal proofs](../../lean/Proofs/KzgComputeCellsEqual.lean) satisfy the [expected statements](../../tests/runner/lean/ExpectedKzgComputeCells.lean) on all seven targets and six accelerated profiles. The [linked image checks](../../tests/runner/check_kzg_compute_cells_linked_images.py) cover the wrapper, blob parser, coefficient transform, extension, their dependencies, constants and RISC-V fetch suffixes. The loader must preserve their bytes and relative placement.

## Function `crypto_kzg_compute_cells_and_kzg_proofs`

Extends a blob and writes its 128 cells and the proof of each cell (`computeCellsAndKzgProofs`).

### Signature

```
crypto_kzg_compute_cells_and_kzg_proofs(settings, blob, scratch, cells, proofs) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `settings` | input | [`KzgSettings`](kzg.md#type-kzgsettings) |
| `blob` | input | [`Blob`](kzg.md#type-blob) |
| `scratch` | scratch | [`KzgScratch`](kzg.md#type-kzgscratch) |
| `cells` | output | `Cells` |
| `proofs` | output | `CellProofs` |

### Returns

- `CRYPTO_OK` writes the 128 cells and their proofs.
- `CRYPTO_BUFFER_TOO_SMALL` leaves both outputs unchanged when the accessible scratch size is below 2097152 bytes.
- `CRYPTO_INVALID_ENCODING` leaves both outputs unchanged when any blob field encoding is at least r. Scratch may contain the decoded prefix.

### Caller must

- Use a `settings` buffer from `crypto_kzg_trusted_setup_of_bytes` with the 4096 canonical on-curve monomial G1 points of the public trusted setup.
- Supply readable inputs and independently sized writable buffers. Align settings, scratch, cells and proofs to eight bytes. Set the eight-byte little-endian scratch header to its actual accessible size, at least eight bytes.
- Keep scratch and both outputs disjoint from one another, the inputs, stack and loaded image for the entire call.
- Treat the setup, blob, capacity, buffer addresses, stack address, return link and target image as public. The caller controls preparation, timing and disclosure of outputs, status and temporary storage.

### Function does

- Checks `scratch` first, then the blob.
- Writes the cells of `crypto_kzg_compute_cells`.
- Computes H_d = sum_i f_(i + 64 d) [s^i] for d = 1 to 63, with f the 4096 coefficients of p and [s^i] the monomial points of `settings`, each with `crypto_kzg_g1_lincomb`.
- Takes the FFT in G1 of H_1, ..., H_63, padded with the point at infinity to 128, over the 128-th roots of unity (`fftG1`), and writes the results in bit-reversed order, compressed (`computeCellsAndKzgProofsPolynomialcoeff`, the method of FK20).

### Function never

- Depends on previous output bytes, stack data or scratch bytes beyond the size header.
- Writes more than `scratch`, `cells`, `proofs` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Effects

The synchronous call performs no callbacks or OS operations. It releases all borrows on return.

### Limits

- The stack limit including callees is 2424 bytes on x86-64 including the incoming return address, 2560 bytes on ARM64 and 2704 bytes on RISC-V.
- The modeled instruction bounds are 314202468011 on x86-64, 142341131812 on ARM64 and 269774903137 on RISC-V.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_compute_cells_and_kzg_proofs` (`_crypto_kzg_compute_cells_and_kzg_proofs` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `settings`, `blob`, `scratch`, `cells`, `proofs`.

### Reference

The [Lean reference](../../lean/Reference/KzgComputeCellsAndKzgProofs.lean) checks scratch capacity before applying EthLib’s [computeCellsAndKzgProofs](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Cells.lean#L229-L236) to the trusted setup and blob.

### Proofs

The [equal proofs](../../lean/Proofs/KzgComputeCellsAndKzgProofsEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgComputeCellsAndKzgProofs.lean) cover the seven targets and six accelerated profiles. The [linked image checks](../../tests/runner/check_kzg_compute_cells_and_kzg_proofs_linked_images.py) bind the wrapper, blob parser, coefficient transform, FK20 and their transitive callees. The loader supplies the checked bytes, relative placements, constants, execution permissions and RISC-V fetch suffix. The proofs use the baseline ISA timing models and permit only concurrent accesses consistent with the declared borrows.

## Function `crypto_kzg_verify_cell_kzg_proof_batch`

Checks that cells belong to their commitments (`verifyCellKzgProofBatch`).

### Signature

```
crypto_kzg_verify_cell_kzg_proof_batch(settings, commitments, cell_indices, cells, proofs, scratch, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `settings` | input | [`KzgSettings`](kzg.md#type-kzgsettings) |
| `commitments` | input | [`KzgCommitmentList`](kzg.md#type-kzgcommitmentlist) |
| `cell_indices` | input | `CellIndexList` |
| `cells` | input | `CellList` |
| `proofs` | input | [`KzgProofList`](kzg.md#type-kzgprooflist) |
| `scratch` | scratch | [`KzgScratch`](kzg.md#type-kzgscratch) |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Returns

- `CRYPTO_OK`: `valid` holds 1 or 0.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` + `CRYPTO_KZG_SCRATCH_PER_ENTRY` * n bytes, with n the `count` of `commitments`. Nothing is written.
- `CRYPTO_KZG_LENGTH_MISMATCH`: the `count` of `cells`, of `proofs` or of `cell_indices` differs from n. Nothing is written.
- `CRYPTO_KZG_CELL_INDEX`: a cell index is 128 or more. Nothing is written.
- [`CRYPTO_KZG_INVALID_COMMITMENT`](kzg.md#constant-crypto_kzg_invalid_commitment), `CRYPTO_INVALID_ENCODING` or [`CRYPTO_KZG_INVALID_PROOF`](kzg.md#constant-crypto_kzg_invalid_proof): the first commitment, cell or proof that fails its check, in that order. Nothing is written.

### Caller must

- Pass a `settings` that `crypto_kzg_trusted_setup_of_bytes` wrote.
- Pass valid lists. They are not checked.
- Set the `size` field of `scratch` to its buffer size.
- Keep `scratch` and `valid` apart from each other and from the inputs.

### Function does

- Checks `scratch` first, then the counts, then the cell indices.
- Checks each commitment in order, and keeps the first of equal commitments, with the index of each cell's commitment among the kept ones.
- Checks the field elements of each cell in order, then each proof in order.
- Computes r, the challenge of `crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge` on the kept commitments.
- Writes 1 when e(LL, [s^64]) e(RL, -[1]) = 1, else 0, with LL = sum_k r^k proof_k and RL = sum_i w_i C_i - [sum_k r^k I_k(s)] + sum_k r^k h_k^64 proof_k (`verifyCellKzgProofBatchImpl`): w_i is the sum of r^k over the cells k of commitment i, I_k the polynomial of degree below 64 with the values of cell k on its coset (`interpolateCosetEvals`), and [s^64] and [1] G2 points 64 and 0 of `settings`.
- An empty batch gives 1.

### Function never

- Reads more than `settings`, the list headers and their entries, and the `size` field of `scratch`.
- Writes more than `scratch`, `valid` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 3952 bytes on x86-64 (return address included), 4096 bytes on ARM64, 4064 bytes on RISC-V, callees included. The RISC-V wrapper releases its 176 local bytes before the pairing check. The second G2 slot holds two disjoint 144-byte G1 temporaries until the sum has been written to the second G1 slot.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_verify_cell_kzg_proof_batch` (`_crypto_kzg_verify_cell_kzg_proof_batch` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). On x86-64, `valid`, the seventh argument, is on the stack.
- Argument order: `settings`, `commitments`, `cell_indices`, `cells`, `proofs`, `scratch`, `valid`.

### Reference

- [Lean reference and status mapping](../../lean/Reference/KzgVerifyCellKzgProofBatch.lean)

### Proofs

The [commitment scan](../../lean/Proofs/KzgVerifyCellKzgProofBatch/Distinct.lean)
retains the same entries and positions as EthLib. Each position is in range
and the retained list passes the duplicate check. The [reference proof](../../lean/Proofs/KzgVerifyCellKzgProofBatch/Result.lean)
connects successful parsing to the core verifier. The [interpolation proof](../../lean/Proofs/KzgVerifyCellKzgProofBatch/Interpolation.lean)
covers the encoded scalar product and sum for each of the 64 coefficients.
The [pairing proof](../../lean/Proofs/KzgVerifyCellKzgProofBatch/Pairing.lean)
reduces the core verifier to its four weighted sums and final pairing.
The [scratch proof](../../lean/Proofs/KzgVerifyCellKzgProofBatch/Capacity.lean)
covers counts for which the required byte size exceeds a 64-bit word.

The [`equal` claim](../../tests/runner/lean/ExpectedKzgVerifyCellKzgProofBatchStandard.lean)
covers ARM64, x86-64 with and without ADX, and RISC-V.
The [verification scope](../../lean/verification-scope.json) records the
target profiles, bounds, callees and loader requirements.
The proof follows list validation, the challenge, interpolation, weighted point operations and the final pairing. The admission conditions include resources for the challenge and the saved stack words and return permissions at validation exits.

The two runs agree on the setup, input bytes, lengths, capacity, layout,
stack pointer and return address. Previous output, scratch payload and
uninitialised stack bytes may differ. The caller controls input preparation,
invocation timing and subsequent disclosure of the results. The timing
claim covers modeled instruction observations.
The [runner](../../tests/runner/check_kzg_cell_wrappers_equal.sh)
checks the linked code, ABI vectors, theorem types, axioms and fresh kernel replay.

## Function `crypto_kzg_recover_cells_and_kzg_proofs`

Recovers all cells and proofs of an extended blob from at least half of its cells (`recoverCellsAndKzgProofs`).

### Signature

```
crypto_kzg_recover_cells_and_kzg_proofs(settings, cell_indices, cells, scratch, recovered_cells, recovered_proofs) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `settings` | input | [`KzgSettings`](kzg.md#type-kzgsettings) |
| `cell_indices` | input | `CellIndexList` |
| `cells` | input | `CellList` |
| `scratch` | scratch | [`KzgScratch`](kzg.md#type-kzgscratch) |
| `recovered_cells` | output | `Cells` |
| `recovered_proofs` | output | `CellProofs` |

### Returns

- `CRYPTO_OK`: `recovered_cells` and `recovered_proofs` hold all the cells and proofs.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` bytes. Nothing is written.
- `CRYPTO_KZG_LENGTH_MISMATCH`: the `count` of `cells` differs from the `count` of `cell_indices`. Nothing is written.
- `CRYPTO_KZG_NOT_ENOUGH_CELLS`: fewer than 64 cells. Nothing is written.
- `CRYPTO_KZG_TOO_MANY_CELLS`: more than 128 cells. Nothing is written.
- `CRYPTO_KZG_CELL_INDEX`: a cell index is 128 or more. Nothing is written.
- `CRYPTO_KZG_INDICES_NOT_ASCENDING`: the cell indices are not strictly ascending. Nothing is written.
- `CRYPTO_INVALID_ENCODING`: a field element of a cell is r or more. Nothing is written.

### Caller must

- Pass a `settings` that `crypto_kzg_trusted_setup_of_bytes` wrote.
- Pass valid lists. They are not checked.
- Set the `size` field of `scratch` to its buffer size.
- Keep `scratch`, `recovered_cells` and `recovered_proofs` apart from each other and from the inputs.

### Function does

- Checks `scratch` first, then the rules in the order of the Returns list.
- Puts the values of the cells in their places of the extended blob, with zeros for the missing cells, and in natural order: E.
- Builds Z, the polynomial that vanishes on the points of the missing cells: the short vanishing polynomial on their bit-reversed 128-th roots of unity, with coefficient i moved to 64 i (`constructVanishingPolynomial`).
- Takes P Z as the inverse FFT of the products of E and the FFT of Z, then P as the quotient of the coset FFTs of P Z and of Z, with shift 7, by one batch inversion and an inverse coset FFT (`recoverPolynomialcoeff`).
- Writes the cells and proofs of the first 4096 coefficients of P, as `crypto_kzg_compute_cells_and_kzg_proofs` does.

### Function never

- Reads more than `settings`, the list headers and their entries, and the `size` field of `scratch`.
- Writes more than `scratch`, `recovered_cells`, `recovered_proofs` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 2456 bytes on x86-64 (2448 below the entry stack pointer plus the 8-byte return address), 2560 bytes on ARM64, 2720 bytes on RISC-V, callees included. These bounds include the FK20 call and the wrapper frames of 96, 96 and 128 bytes respectively.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_recover_cells_and_kzg_proofs` (`_crypto_kzg_recover_cells_and_kzg_proofs` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `settings`, `cell_indices`, `cells`, `scratch`, `recovered_cells`, `recovered_proofs`.

### Reference

- [Lean reference and status mapping](../../lean/Reference/KzgRecoverCellsAndKzgProofs.lean)

### Proofs

The [index checks](../../lean/Proofs/KzgRecoverCellsAndKzgProofs/Order.lean)
and [missing-cell bounds](../../lean/Proofs/KzgRecoverCellsAndKzgProofs/Missing.lean)
cover the allowed range of 64 to 128 cells. The
[ARM64](../../lean/Proofs/KzgRecoverCellsAndKzgProofs/ARMRange.lean),
[x86-64](../../lean/Proofs/KzgRecoverCellsAndKzgProofs/X86Range.lean) and
[RV64](../../lean/Proofs/KzgRecoverCellsAndKzgProofs/RISCVRange.lean)
proofs follow the two count comparisons through the status write for
too few or too many cells. The [reference proof](../../lean/Proofs/KzgRecoverCellsAndKzgProofs/Result.lean)
shows that recovery from accepted cells yields exactly 4096 coefficients and
passes them to the FK20 specification.

The [`equal` claim](../../tests/runner/lean/ExpectedKzgRecoverCellsAndKzgProofsStandard.lean)
covers ARM64, x86-64 with and without ADX, and RISC-V.
The [verification scope](../../lean/verification-scope.json) records the
target profiles, bounds, callees and loader requirements.
The proof follows validation, polynomial reconstruction, the FK20 call and both output writes. The caller supplies the delegated FK20 session and the access and return permissions required at each reachable call site.

The two runs agree on the setup, input bytes, lengths, capacity, layout,
stack pointer and return address. Previous output, scratch payload and
uninitialised stack bytes may differ. The caller controls input preparation,
invocation timing and subsequent disclosure of the results. The timing
claim covers modeled instruction observations.
The [runner](../../tests/runner/check_kzg_cell_wrappers_equal.sh)
checks the linked code, ABI vectors, theorem types, axioms and fresh kernel replay.

## Function `crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge`

Computes the challenge r of the cell check (`computeVerifyCellKzgProofBatchChallenge`, `computeVerifyCellKzgProofBatchChallengeExport`).

### Signature

```
crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge(commitments, commitment_indices, cell_indices, cells, proofs, scratch, challenge) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `commitments` | input | [`KzgCommitmentList`](kzg.md#type-kzgcommitmentlist) |
| `commitment_indices` | input | `CommitmentIndexList` |
| `cell_indices` | input | `CellIndexList` |
| `cells` | input | `CellList` |
| `proofs` | input | [`KzgProofList`](kzg.md#type-kzgprooflist) |
| `scratch` | scratch | [`KzgScratch`](kzg.md#type-kzgscratch) |
| `challenge` | output | [`KzgFieldElement`](kzg.md#type-kzgfieldelement) |

### Returns

- `CRYPTO_OK`: `challenge` holds r.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` + `CRYPTO_KZG_SCRATCH_PER_ENTRY` * (m + n) bytes, with m the `count` of `commitments` and n the `count` of `commitment_indices`. The challenge is unchanged.
- `CRYPTO_KZG_LENGTH_MISMATCH`: the `count` of `cell_indices`, of `cells` or of `proofs` differs from n. The challenge is unchanged.
- [`CRYPTO_KZG_INVALID_COMMITMENT`](kzg.md#constant-crypto_kzg_invalid_commitment): a commitment breaks its rule. The challenge is unchanged.
- `CRYPTO_KZG_COMMITMENT_INDEX`: a commitment index is m or more. The challenge is unchanged.
- `CRYPTO_KZG_CELL_INDEX`: a cell index is 128 or more. The challenge is unchanged.
- [`CRYPTO_KZG_INVALID_PROOF`](kzg.md#constant-crypto_kzg_invalid_proof): a proof breaks its rule. The challenge is unchanged.
- `CRYPTO_INVALID_ENCODING`: a field element of a cell is r or more. The challenge is unchanged.

### Caller must

- Supply five well-formed lists with independently established accessible sizes. The commitment and proof encodings, cell values and indices may be invalid.
- Set the `size` field of `scratch` to its buffer size.
- Keep `scratch` and `challenge` apart from one another, the inputs, stack, code and constants. Align all buffers and list parts to eight bytes.
- Treat the lists, addresses, capacity, stack location, return link and selected image as public. The caller controls invocation timing and use of the result.

### Function does

- Compares the number of complete 8192-byte blocks in `scratch` with 256 + m + n. A byte requirement above the u64 range always reports insufficient space.
- Leaves scratch untouched on insufficient space and length mismatch. Later failures may leave intermediate values in scratch.
- Checks `scratch` first, then the rules in the order of the Returns list, as `computeVerifyCellKzgProofBatchChallengeExport` does.
- Computes SHA-256 of "RCKZGCBATCH__V1_" || I2OSP(4096, 8) || I2OSP(64, 8) || I2OSP(m, 8) || I2OSP(n, 8) || the commitments || for each cell k: I2OSP(commitment index, 8) || I2OSP(cell index, 8) || its 64 values || proof_k, takes it as a big-endian number mod r, and writes it as 32 big-endian bytes.

### Function never

- Uses the initial contents of scratch beyond the `size` field or the initial contents of the output.
- Writes more than `scratch`, `challenge` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Reserve 2656 stack bytes on x86-64 including the incoming return slot, 2832 bytes on ARM64 and 2992 bytes on RISC-V. The bounds include the calls to G1 validation. The x86-64 caller also supplies the seventh argument in the next eight bytes above the return slot.

### ABI

- Role: L2.
- Symbol: `crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge` (`_crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). On x86-64, `challenge`, the seventh argument, is on the stack.
- Argument order: `commitments`, `commitment_indices`, `cell_indices`, `cells`, `proofs`, `scratch`, `challenge`.

### Reference

The [Lean reference](../../lean/Reference/KzgComputeVerifyCellKzgProofBatchChallenge.lean) checks list lengths, indices, point encodings and cell encodings in [EthLib’s export order](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Exports/Kzg.lean#L211-L247). It computes the challenge with [EthLib’s cell transcript](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Cells.lean#L239-L271).

### Proofs

The [expected statements](../../tests/runner/lean/ExpectedKzgComputeVerifyCellKzgProofBatchChallenge.lean) check the [ARM64](../../lean/Proofs/KzgComputeVerifyCellKzgProofBatchChallenge/ARMEqual.lean), [RISC-V](../../lean/Proofs/KzgComputeVerifyCellKzgProofBatchChallenge/RISCVEqual.lean) and [x86-64](../../lean/Proofs/KzgComputeVerifyCellKzgProofBatchChallenge/X86Equal.lean) proofs for the [registered targets](../../lean/verification-scope.json). They cover the exact status and 32 output bytes on success, preservation of the output on error, preservation of scratch on capacity and length errors, return through the core ABI and the bounds on memory access. The step bound adds 192 wrapper steps to the validation and success budgets for the request and image. Calls with the same public inputs have matching observations and costs under the baseline ISA timing models.

The loader supplies the [checked linked images](../../tests/runner/check_kzg_compute_verify_cell_kzg_proof_batch_challenge_linked_images.py), relative placements, constants and execution permissions for the wrapper and its callees. The caller supplies the stack space above and keeps the declared borrows valid throughout execution. Concurrent accesses must respect those borrows. ARM64 uses unprivileged scratch addresses below 2^62 and permits arbitrary initial FPCR contents. RISC-V requires ordinary board RAM and the mapped instruction fetch suffix. On x86-64 the caller clears the direction flag and supplies public access permissions and canonical mappings for the selected baseline or accelerated image.

## Function `crypto_kzg_fft`

Computes a forward or inverse scalar-field FFT in place.

### Signature

```
crypto_kzg_fft(vals, n, roots, inverse) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `vals` | state | n consecutive [FrElement](kzg.md#type-frelement) values |
| `n` | input | One little-endian u64 with value 2ᵏ, where 1 ≤ k ≤ 58 |
| `roots` | input | n consecutive FrElement values in exponent order |
| `inverse` | input | One little-endian u64, 0 for forward or 1 for inverse |

### Returns

- `CRYPTO_OK` (0) with the transformed values in `vals`.

### Caller must

- Pass four eight-byte-aligned pointers. Establish both array extents of 32n bytes and both scalar extents of eight bytes independently, without address wraparound. Use canonical Montgomery residues in both arrays. For a transform over a root of unity, supply its consecutive powers starting with one.
- Provide exclusive read and write access to `vals`. Keep the three input buffers readable and stable. Keep writable regions separate from the inputs, code and literal pools. Provide the core ABI stack, return address and checked program for the selected profile. Concurrent calls need separate stacks and writable buffers.
- Treat the profile, addresses, count and direction as public. Protect both arrays and the stack temporaries. Control the preparation and timing of calls and disclosure of the transformed state. The instruction model covers architectural traces and assumes operand-independent timing for the instructions used.

### Function does

- Permute the values into bit-reversed order. For each block size 2h, set m = n / (2h). Combine each pair x and y at offsets r and r + h for 0 ≤ r < h into x + t and x − t, where t is y times root mr.
- For the inverse transform, use root (n − i) mod n in place of root i, then divide each result by n. Store canonical Montgomery residues.

### Function never

- Writes outside `vals` and its stack, retains access after return, invokes callbacks or calls the OS.
- Chooses branches, memory addresses or callees based on the field elements or initial contents of the stack workspace.

### Limits

The stack including callees requires 208 bytes on x86-64 including the incoming return address, 160 bytes on ARM64 and 256 bytes on RISC-V. Let B = k(n/2 + 2) + 2 + n. The instruction bounds include all six call sites.

| ISA | Instruction bound |
|---|---|
| x86-64 | 74 + n(49 + 8k) + 2640B |
| ARM64 | 57 + 24n + 2202B |
| RISC-V | 60 + 4k + n(44 + 7k) + 3966B |

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fft`, local to its object.
- Convention: the section 6 core ABI with an unsigned eight-byte status in the integer return register.
- Argument order: `vals`, `n`, `roots`, `inverse`.

### Reference

[The Lean reference](../../lean/Reference/KzgFft.lean) decodes the two arrays, applies [EthLib fftField at 784bccaf](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Fft.lean#L122) and encodes the result. Equality holds for any canonical table of the specified length.

### Proofs

The [equal declarations](../../lean/Proofs/KzgFftEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgFft.lean) cover all seven targets and six accelerated profiles. The [linked image check](../../tests/runner/check_kzg_fft_linked_images.py) covers the wrapper, bit reversal, field multiplication, addition and subtraction, literals and RISC-V fetch suffix. The loader must preserve the checked bytes and relative addresses.

## Function `crypto_kzg_shift_vals`

Multiplies each value at index `i` by `factor^i` in place.

### Signature

```
crypto_kzg_shift_vals(vals, count, factor) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `vals` | state | `*mut FrElement` to `n` consecutive [scalar field elements](kzg.md#type-frelement) |
| `count` | input | `*const u64` to the little-endian word containing `n` |
| `factor` | input | `*const FrElement` to one [scalar field element](kzg.md#type-frelement) |

### Caller must

- Pass 8-byte-aligned pointers. Establish a nonwrapping, readable and writable `32 * n` byte state extent and readable, nonwrapping extents of 8 bytes for `count` and 32 bytes for `factor`. Pass canonical BLS12-381 scalar Montgomery residues for the state and factor.
- Grant readable and writable stack space below the aligned entry stack pointer as specified under Limits. Keep the state and that stack space disjoint from one another and from the read-only input, code, and literal regions. The two read-only inputs may overlap. Keep the readable x86-64 saved return slot disjoint from the state and writable stack.
- Provide the linked shift and FrMul instruction bytes with execute access, and with read access on ARM64 and x86-64. Provide the readable, 8-byte-aligned constant regions with Montgomery one, the scalar modulus, and the FrMul negative inverse. On RV64, the executable fetch region includes the linked two-byte `0100` suffix after each modeled instruction image, as separately checked for the shift and FrMul, and the modeled execution uses the scalar Sail board and RAM window.
- Provide the core ABI entry state and return location. Entry SP is 16-byte aligned on ARM64 and RV64 and is 8 modulo 16 on x86-64. The return address is 4-byte aligned on ARM64, 2-byte aligned on RV64, and canonical on x86-64.
- Treat `n`, the linked image and operand addresses, entry stack pointer, and return location as public. During the call, preserve the protected bytes against environmental writes and grant exclusive access to the state and writable stack. Concurrent reads of shared regions and changes outside the protected regions are permitted within the ABI model.

### Function does

- Loads the public count, starts at Montgomery one, and for each element updates the state and advances the power by multiplying by the factor.
- Calls FrMul twice per element with each output scratch slot disjoint from both inputs, then copies the result to the state or the current power.
- Returns 64-bit status `0` and preserves the core ABI. ARM64 preserves FPCR for every initial FPCR and preserves `x18`. RV64 preserves Sail system registers.

### Function never

- Accesses the state when `n = 0`.
- Writes outside the state extent and its granted stack space.
- Makes an OS call.
- Changes the modeled instruction and data-access trace based on the values, factor, or initial stack bytes. Paired executions may use independent permitted environmental schedules.

### Limits

| ISA | Own stack below entry SP | Readable and writable stack including callees | Modeled instruction bound |
|---|---:|---:|---|
| x86-64 | 120 bytes | 168 bytes | `(25 + 2 * L) * n + 32` |
| ARM64 | 160 bytes | 160 bytes | `459 * n + 29` |
| RV64 | 176 bytes | 256 bytes | `(68 + 2 * L) * n + 63` |

`L` is the qualified FrMul instruction count for the row's ISA and includes its return. The separate x86-64 saved return address is an 8-byte readable slot at entry SP.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_shift_vals`, local to its object.
- Convention: [core ABI, §6](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md#6-function-interface). The three pointers use the core integer argument registers in order.
- Argument order: `vals`, `count`, `factor`.
- The linked forward and inverse coset FFT paths and cell interpolation use this calling convention.

### Reference

- The [Lean reference](../../lean/Reference/KzgShiftVals.lean) decodes Montgomery bytes with `FrInverse.decode` and uses `shiftVals` and `shiftValsAux` from EthLib revision `784bccaf1632af158cbe8fd7c056137cfd6c47b8`.

### Proofs

- `equal`: [Typed statement](../../tests/runner/lean/ExpectedKzgShiftVals.lean). [ARM64](../../lean/Proofs/KzgShiftVals/ARMEqual.lean), [x86-64](../../lean/Proofs/KzgShiftVals/X86Equal.lean), and [RV64](../../lean/Proofs/KzgShiftVals/RISCVEqual.lean) prove the exact in-place bytes, zero status, ABI and memory frames, and paired public traces at every allowed length. Linked qualification covers the seven OS/ISA profiles below and their six accelerated `-sha` variants.

## Function `crypto_kzg_coset_fft`

Transforms a polynomial in place over the coset generated by 7.

### Signature

```
crypto_kzg_coset_fft(vals, n, roots, inverse) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `vals` | state | n [FrElement](kzg.md#type-frelement) values |
| `n` | input | pointer to a little-endian u64 length |
| `roots` | input | n FrElement values in forward root order |
| `inverse` | input | pointer to a little-endian u64 direction bit |

### Returns

- `CRYPTO_OK` (0) with the transformed values in `vals`.

### Caller must

- Set the length to `2^k` for `1 ≤ k < 59`. Use 0 for the forward transform or 1 for the inverse. Supply canonical Montgomery residues in both arrays. Supply powers of a primitive n-th root in natural order for the usual coset transform.
- Pass eight-byte-aligned pointers with nonwrapping readable extents. Grant exclusive write access to `vals` and the stack. Keep both disjoint from each other, the inputs, the executable image and its constants. Supply the ABI stack and return address.
- Treat addresses, length, direction and profile as public. Protect the data and stack temporaries. Control call timing and result disclosure. The architectural trace model assumes operand-independent instruction timing.

### Function does

- For the forward transform, multiply element i by 7 raised to i, then run the FFT. For the inverse, run the inverse FFT, then multiply element i by the inverse of 7 raised to i.

### Function never

- Writes outside `vals` and the stack, retains access after return, makes callbacks or calls the OS.
- Selects branches, addresses or callees based on the residues or initial stack contents.

### Limits

The stack bounds include all callees and the x86-64 return address. Let F(k) be the [FFT instruction bound](#function-crypto_kzg_fft) for the same ISA.

| ISA | Stack bytes | Instruction bound |
|---|---|---|
| x86-64 | 280 | `30 + (601 * 2^k + 32) + F(k)` |
| ARM64 | 256 | `28 + (459 * 2^k + 29) + F(k)` |
| RISC-V | 368 | `44 + (882 * 2^k + 63) + F(k)` |

### ABI

- Role: L0.
- Symbol: `crypto_kzg_coset_fft`, local to its object.
- Convention: the section 6 core ABI with an unsigned eight-byte status in the integer return register.
- Argument order: `vals`, `n`, `roots`, `inverse`.

### Reference

[The Lean reference](../../lean/Reference/KzgCosetFft.lean) decodes the supplied arrays, applies [EthLib cosetFftField at 784bccaf](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Fft.lean#L199) and encodes the result.

### Proofs

The [equal declarations](../../lean/Proofs/KzgCosetFftEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgCosetFft.lean) cover all seven targets and six accelerated profiles. The loader must preserve the bytes and relative addresses of the [linked image](../../tests/runner/check_kzg_coset_fft_linked_images.py), including both shift factors, the FFT and shift callees, their dependencies and the RISC-V fetch suffixes.

## Function `crypto_kzg_eval_to_coeff`

Converts the 4096 evaluations of a blob polynomial to coefficients in place.

### Signature

```
crypto_kzg_eval_to_coeff(poly, roots) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `poly` | state | 4096 [FrElement](kzg.md#type-frelement) values |
| `roots` | output | 4096 FrElement values |

### Returns

- `CRYPTO_OK` (0) with the coefficients in `poly` and the forward roots in `roots`.

### Caller must

- Establish two exclusive, disjoint, eight-byte-aligned regions of 131072 readable and writable bytes each without wraparound. Supply canonical Montgomery residues in `poly`. Initial bytes of `roots` are arbitrary.
- Provide the ABI stack and return address. Keep both buffers and the stack separate from each other, the code and the linked constants. Concurrent callers need separate writable memory.
- Treat addresses and the profile as public. Protect both buffers and stack temporaries. Control call timing and disclosure of results. The architectural trace model assumes operand-independent instruction timing.

### Function does

- Write the powers of the 4096-th root of unity in natural order. Permute the evaluations into bit-reversed order and run the inverse FFT. Store the coefficients in increasing degree order.

### Function never

- Writes outside the two buffers and stack, keeps access after return, makes callbacks or calls the OS.
- Selects branches, memory addresses or callees based on the field elements or prior output and stack contents.

### Limits

The bounds include all callees and the x86-64 return address.

| ISA | Stack bytes | Instruction bound |
|---|---|---|
| x86-64 | 400 | 81206549 |
| ARM64 | 464 | 64437107 |
| RISC-V | 592 | 119183637 |

### ABI

- Role: L0.
- Symbol: `crypto_kzg_eval_to_coeff`, local to its object.
- Convention: the section 6 core ABI with an unsigned eight-byte status in the integer return register.
- Argument order: `poly`, `roots`.

### Reference

[The Lean reference](../../lean/Reference/KzgEvalToCoeff.lean) decodes the evaluations, applies [EthLib polynomialEvalToCoeff at 784bccaf](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Polynomials.lean#L245) and encodes the coefficients. The proof also checks the roots left in the second buffer.

### Proofs

The [equal declarations](../../lean/Proofs/KzgEvalToCoeffEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgEvalToCoeff.lean) cover all seven targets and six accelerated profiles. The loader must preserve the bytes and relative addresses of the [checked linked image](../../tests/runner/check_kzg_eval_to_coeff_linked_images.py), including the roots, bit reversal and FFT callees, their dependencies, constants and the RISC-V fetch suffix.

## Function `crypto_kzg_extended_cells`

Evaluates a polynomial on the extended domain and writes its 128 cells in EIP-7594 order.

### Signature

```
crypto_kzg_extended_cells(coeff, values, roots, cells) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `coeff` | input | 4096 [FrElement](kzg.md#type-frelement) values |
| `values` | output | 8192 FrElement values |
| `roots` | output | 8192 FrElement values |
| `cells` | output | [Cells](#type-cells) |

### Caller must

- Provide disjoint, 8-byte-aligned buffers of the stated sizes. Keep every writable range disjoint from the stack, code and constants.
- Supply canonical Montgomery residues as 32-byte little-endian values, starting with the constant coefficient.
- Keep the target profile, buffer addresses, stack pointer and return link public. The caller controls when the function runs and who can observe its results.

### Function does

- Copy the coefficients to `values` and extend the polynomial with 4096 zero coefficients.
- Fill `roots` with the 8192 forward roots of unity in order of increasing exponent.
- Apply the forward FFT and reverse the 13-bit indices of its evaluations in `values`.
- Write 64 consecutive evaluations per cell, each encoded as a canonical 32-byte big-endian integer. Return status zero.

### Function never

- Read the initial contents of an output as input or modify the coefficients.
- Write outside the three outputs and its stack, make an OS call or retain a buffer.

### Limits

The stack bounds include callees and the x86-64 return address.

| ISA | Stack bytes | Instruction bound |
|---|---|---|
| x86-64 | 400 | 176075193 |
| ARM64 | 464 | 140106923 |
| RISC-V | 592 | 259053598 |

### ABI

- Role: L0.
- Symbol: `crypto_kzg_extended_cells`, local to its object.
- Convention: the section 6 core ABI with an unsigned eight-byte status in the integer return register.
- Argument order: `coeff`, `values`, `roots`, `cells`.

### Reference

The [Lean reference](../../lean/Reference/KzgExtendedCells.lean) applies EthLib’s [extendedEvaluations and cellsOfExtendedEvaluations](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Cells.lean#L126-L148) to the decoded coefficients.

### Proofs

The [equal theorems](../../lean/Proofs/KzgExtendedCellsEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgExtendedCells.lean) cover all seven targets and six accelerated profiles. The [image checks](../../tests/runner/check_kzg_extended_cells_linked_images.py) bind the wrapper, roots, FFT, bit reversal, field serialization, their callees, constants and RISC-V fetch suffixes. The loader must preserve their bytes and relative placement.

## Function `crypto_kzg_g1_fft`

Transforms an array of G1 points in place.

### Signature

```
crypto_kzg_g1_fft(vals, n, roots) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `vals` | state | n [G1Point](bls12-381.md#type-g1point) values in Jacobian coordinates |
| `n` | input | An eight-byte little-endian count |
| `roots` | input | n [FrElement](kzg.md#type-frelement) multipliers |

### Returns

- `CRYPTO_OK` (zero).

### Caller must

- Pass three eight-byte-aligned pointers. Establish readable extents of 144n, 8 and 32n bytes independently of the stored count. Require n = 2^k with k ≥ 1 and 144n < 2^64. Check the address ranges without wraparound.
- Hold `vals` exclusively for reading and writing. Keep it disjoint from both read-only inputs, which may overlap. Keep the private aligned stack apart from all arguments and keep writable regions apart from code and constants.
- Supply canonical Montgomery coordinates representing points on E1, including infinity, and canonical Montgomery field elements. For an ordinary forward transform use successive powers of an n-th root of unity. The reference accepts any canonical table of this length.

### Function does

- Permutes the points into bit-reversed order. At each of k stages, each butterfly multiplies the upper point by the corresponding table element and writes the sum and difference with the lower point.
- Returns canonical Montgomery coordinates for points projectively equal to the corresponding EthLib outputs. The two temporary points and the scalar occupy 320 bytes of private stack space.

### Function never

- Writes outside the state and its stack, retains access after return, invokes callbacks or makes OS calls.
- Uses point coordinates, field elements or initial stack contents to choose branches, memory addresses or call targets.

### Confidentiality

- The order, addresses, stack placement, return linkage and target profile are public. Points and multipliers may be secret. The caller controls disclosure of the transformed state, protects temporary stack contents and uses the same policy for preparation, invocation timing and later use.

### Limits

The stack bounds include nested calls and the incoming return address on x86-64.

| ISA | Own stack bytes | Total stack bytes |
|---|---|---|
| x86-64 | 400 | 2288 |
| ARM64 | 416 | 2368 |
| RISC-V | 432 | 2480 |

### ABI

- Role: L0.
- Symbol: `crypto_kzg_g1_fft`, local to its object.
- Convention: the section 6 core ABI with an unsigned eight-byte status in the integer return register.
- Argument order: `vals`, `n`, `roots`.

### Reference

[The Lean reference](../../lean/Reference/KzgG1Fft.lean) applies [EthLib fftG1 at 784bccaf](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Fft.lean#L178-L181) to the decoded arrays.

### Proofs

The [equal declarations](../../lean/Proofs/KzgG1FftEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgG1Fft.lean) cover all seven targets and six accelerated profiles. The [artifact check](../../tests/runner/check_kzg_g1_fft_linked_images.py) binds the wrapper, stride literal, six calls and transitive child images. The loading environment preserves these images, their constant pools, and the RISC-V fetch suffix. The external caller establishes the memory, ownership and timing conditions above.

For n = 2^k, the modeled instruction bound is R + (k × (n / 2 + 2) + 1) × (8 × P) + 44. R bounds bit reversal and P includes the nested group and scalar operations.

| ISA | R | P |
|---|---|---|
| x86-64 | 25 + n × (161 + 8k) | 9,403,672 |
| ARM64 | 8 + 66n | 4,173,486 |
| RISC-V | 11 + 4k + n × (156 + 7k) | 8,075,357 |

## Function `crypto_kzg_fk20`

Computes the cells and the proofs of 4096 coefficients (`computeCellsAndKzgProofsPolynomialcoeff`).

### Signature

```
crypto_kzg_fk20(settings, coeff, work, cells, proofs) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `settings` | input | [`KzgSettings`](kzg.md#type-kzgsettings) |
| `coeff` | input | 4096 [`FrElement`](kzg.md#type-frelement) values |
| `work` | scratch | 720896 bytes |
| `cells` | output | `Cells` |
| `proofs` | output | `CellProofs` |

### Caller must

- Supply five 8-byte-aligned regions. The settings occupy 1,198,368 bytes. At byte offset 589,824, the 4,096 monomial G1 points must be canonical on-curve Jacobian representatives of the trusted setup in Montgomery form. The 131,072 coefficient bytes encode 4,096 canonical Montgomery residues in increasing degree order.
- Treat coefficients and the trusted setup as public. The linear combinations can branch on the scalars. The caller controls input preparation, invocation timing and disclosure of both outputs and scratch.
- Reserve 720,896 bytes of work, 262,144 bytes of cells and 6,144 bytes of proofs. Keep the stack separate from all five regions. Keep the inputs and loaded code and constants stable, and give this call exclusive access to its writable space through return.
- Keep `work`, `cells` and `proofs` apart from each other and from the inputs.

### Function does

- Writes the cells with `crypto_kzg_extended_cells`.
- Computes H_d = the sum of coeff[i + 64 d] [s^i] for d = 1 to 63, with `crypto_kzg_g1_lincomb` on the monomial points of `settings`.
- Pads the H_d to 128 with the point at infinity, runs `crypto_kzg_g1_fft` over the 128-th roots of unity, puts the points in bit-reversed order, and writes each with `crypto_bls_g1_compress`.
- Returns 128 cells and 128 compressed proofs in the order specified by EthLib. The initial contents of work, output buffers and stack storage do not affect them.

### Function never

- Writes more than `work`, `cells` and `proofs` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_fk20`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `settings`, `coeff`, `work`, `cells`, `proofs`.

### Reference

The [Lean reference](../../lean/Reference/KzgFk20.lean) calls [EthLib at 784bccaf](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Cells.lean#L162) with the decoded coefficient vector.

### Proofs

The [equal declarations](../../lean/Proofs/KzgFk20Equal.lean) and [expected statements](../../tests/runner/lean/ExpectedKzgFk20.lean) cover seven targets and six accelerated profiles. The [artifact checks](../../tests/runner/check_kzg_fk20_linked_images.py) bind the wrapper, six call sites, transitive callees, Montgomery one, order, point count, stride and RISC-V fetch suffix. The loader must preserve this placement and these bytes. The external caller provides the ABI state, return link, memory access and scheduling conditions. The timing claim covers modeled instruction and address traces under the stated ISA timing assumptions.

| ISA | Stack bytes including callees below entry SP | Modeled instruction bound |
|---|---:|---:|
| x86-64 | 2,352 | 314,119,164,200 |
| ARM64 | 2,464 | 142,275,564,100 |
| RISC-V | 2,592 | 269,647,330,768 |

## Function `crypto_kzg_cell_challenge`

Computes r, the Fiat-Shamir challenge of the cell check (`computeVerifyCellKzgProofBatchChallenge`).

### Signature

```
crypto_kzg_cell_challenge(request, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `request` | input | [`CellChallengeRequest`](#type-cellchallengerequest) |
| `scratch` | scratch | Size in bytes as a little-endian u64 followed by workspace |
| `result` | output | [`FrElement`](kzg.md#type-frelement) |

### Returns

- `0` on success.
- `1` (`BUFFER_TOO_SMALL`) if the scratch size is below 112 + 48 m + 2112 n bytes.

### Caller must

- Pass a well-formed request with m commitments, n entries and canonical cell values. The SHA-256 message length 48 + 48 m + 2112 n must be below 2^61 bytes.
- Supply the 8-byte scratch header even for a short buffer. Initialize it to the accessible byte extent including the header.
- Align the buffers to 8 bytes. Keep the full scratch and result ranges disjoint from each other, the request, every range it names, the code, constants and stack.

### Function does

- Checks the scratch size before writing the transcript. On a short buffer it leaves the result and scratch unchanged.
- On success, builds the transcript of `crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge` in a `ByteList` starting 8 bytes into scratch. Its size includes its own header and the transcript. The 32-byte digest follows the list.
- Copies the canonical cell bytes, hashes the list with `crypto_sha256` and writes the Montgomery encoding of the reduced digest to `result` with `crypto_kzg_fr_from_digest`.

### Function never

- Writes outside `result`, the workspace after the scratch header and its own stack.
- Retains request pointers or makes an OS call.

### Effects

- Borrows the request and all referenced inputs for this call. Only the public counts, capacity, addresses, target and return linkage affect the control flow and memory addresses.

### Limits

- Sufficient scratch is 112 + 48 m + 2112 n bytes including the size word.
- The wrapper uses 64 stack bytes on x86-64 including the return address, 96 on ARM64 and 112 on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_cell_challenge`, local to its object.
- The core ABI in section 6 passes `request`, `scratch` and `result` in that order. The integer return register holds the unsigned 64-bit status.

### Reference

The [equivalence proof](../../lean/Proofs/KzgCellChallenge/EthLib.lean) connects the serialized input directly to [EthLib computeVerifyCellKzgProofBatchChallenge](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Cells.lean). The [Lean reference](../../lean/Reference/KzgCellChallenge.lean) serializes the cell batch transcript using pinned EthLib types and field codecs. It applies EthLib's `Fr.hashToBlsField` and encodes the result as a little-endian Montgomery scalar.

### Proofs

- [Expected `equal` statements](../../tests/runner/lean/ExpectedKzgCellChallenge.lean) for all [registered targets](../../lean/verification-scope.json)

- [ARM64](../../lean/Proofs/KzgCellChallenge/ARMEqual.lean)
- [x86-64](../../lean/Proofs/KzgCellChallenge/X86Equal.lean)
- [RV64](../../lean/Proofs/KzgCellChallenge/RISCVEqual.lean)

The requirements cover the linked SHA-256 and field conversion, the exclusive work, result and stack regions, the ABI, and paired instruction and data-address observations under equal public counts, pointers and return linkage.

## Function `crypto_kzg_check_cell_indices`

Checks that each unsigned cell index is below 128.

### Signature

```
crypto_kzg_check_cell_indices(indices, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `indices` | input | Pointer to `n` little-endian unsigned 64-bit indices |
| `count` | input | Pointer to the little-endian unsigned 64-bit count `n` |

### Returns

- `CRYPTO_OK` (0) when every index is below 128, including an empty array.
- `CRYPTO_KZG_CELL_INDEX` (16) when an index is 128 or more.

### Caller must

- Supply a readable, 8-byte-aligned count word in a nonwrapping address range.
- For nonzero `n`, supply a readable, 8-byte-aligned region of `8 * n` bytes in a nonwrapping address range. The count word and index array may overlap. For `n = 0`, the index pointer may designate inaccessible memory.
- Keep the count and indices available for the call and treat both pointers, the count, and every index as public.

### Function does

- Reads the count word once.
- Reads indices in order and returns at the first index at or above 128.
- Returns `CRYPTO_OK` immediately after reading a zero count.

### Function never

- Writes memory, allocates a stack frame, or makes an OS call.
- Reads an index after the first rejection or beyond the supplied extent.

### Limits

- The x86-64 return reads the ABI return address and advances the stack pointer by 8 bytes. ARM64 and RV64 use the link register and leave the stack pointer unchanged.
- The instruction bound is `5 * n + 4` on ARM64 and `5 * n + 5` on x86-64 and RV64.

### ABI

- Role: L0.
- Symbol: `crypto_kzg_check_cell_indices`, local to its object.
- Core ABI from ARCHITECTURE.md §6.
- The first argument is `indices` and the second is `count`. The return register holds the status.

### Proofs

[equal](../../tests/runner/lean/ExpectedKzgCellIndices.lean) ties all three ISA statements to the pinned [EthLib reference](../../lean/Reference/KzgCellIndices.lean). The bridge connects the return status to the upstream cell-index guard used by batch verification, recovery, and challenge computation. The ISA proofs cover the full unsigned word domain and every valid count. They establish the return status, protected memory and ABI frame, and equal modeled traces and timing costs for equal public inputs.

The linked-image check binds the leaf and argument setup at all three caller sites in thirteen Linux, Windows, and macOS profiles. At entry, the loader supplies the checked bytes and execution permissions. On x86-64, each byte of the leaf image needs a canonical address and an execute grant. The caller may grant writes at any address. RV64 Sail requires the two mapped fetch bytes after the compressed return. Modeled timing assumes instruction costs determined by public observations.

- [ARM64](../../lean/Proofs/KzgCellIndices/ARM64Baseline.lean)
- [x86-64](../../lean/Proofs/KzgCellIndices/X86Baseline.lean)
- [RV64 Sail](../../lean/Proofs/KzgCellIndices/RISCV64Baseline.lean)

## Function `crypto_kzg_interpolate`

Converts one cell in bit-reversed evaluation order to coefficients in ascending degree order.

### Signature

```
crypto_kzg_interpolate(values, shift, basis) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `values` | state | 64 [`FrElement`](kzg.md#type-frelement) values |
| `shift` | input | One [`FrElement`](kzg.md#type-frelement) giving the coset shift |
| `basis` | output | 65 [`FrElement`](kzg.md#type-frelement) values |

### Caller must

- Provide disjoint 8-byte-aligned regions of 2048, 32 and 2080 bytes in argument order. Keep the state and output writable for the call.
- Supply canonical Montgomery residues in `values` and `shift`. The initial contents of `basis` are arbitrary.

### Function does

- Writes the 64 forward roots of unity to `basis[0..64)`.
- Permutes `values` in place, runs the inverse FFT and scales coefficient i by the i-th power of the inverse shift.
- Writes the inverse shift to `basis[64]` and returns status zero. For a zero shift, EthLib defines the inverse as zero, so only the constant coefficient can be nonzero.

### Function never

- Writes outside `values`, `basis` and its own stack.
- Makes an OS call or retains any argument after return.

### Limits

| ISA | Stack bytes including callees and any stacked return address | Instruction bound |
|---|---|---|
| x86-64 | 400 | 1148107 |
| ARM64 | 464 | 876810 |
| RISC-V | 592 | 1647960 |

### ABI

- Role: L0.
- Symbol: `crypto_kzg_interpolate`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `values`, `shift`, `basis`.
- The public parameters of the trace are the argument addresses, stack pointer, return address, code placement and target profile.

### Reference

The [Lean reference](../../lean/Reference/KzgInterpolate.lean) decodes field residues and uses EthLib’s [interpolateCosetEvals](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Kzg/Cells.lean#L102-L119). The result is encoded back into Montgomery form.

### Proofs

The [equal proofs](../../lean/Proofs/KzgInterpolateEqual.lean) cover the [expected statements](../../tests/runner/lean/ExpectedKzgInterpolate.lean) for all seven targets and six accelerated profiles. The caller supplies the memory and ABI conditions. The loader must preserve the [checked code and data](../../tests/runner/check_kzg_interpolate_linked_images.py), including the five direct callees, their dependencies, relative placement, constants and RISC-V fetch suffixes.

## Type `Cell`

The 64 values of one cell of an extended blob (`Cell`).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 32j | `value[j]` | [`KzgFieldElement`](kzg.md#type-kzgfieldelement) | Value j of the cell |

### Rules

- 2048 bytes.
- Valid when each value is below r.

## Type `Cells`

The 128 cells of an extended blob.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 2048i | `cell[i]` | `Cell` | Cell i |

### Rules

- 262144 bytes, at a multiple of 8.

## Type `CellProofs`

The proofs of the 128 cells of an extended blob.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 48i | `proof[i]` | [`KzgProof`](kzg.md#type-kzgproof) | The proof of cell i |

### Rules

- 6144 bytes, at a multiple of 8.

## Type `CellList`

A list of cells.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Offset of the first cell from the buffer start |
| 16 | `count` | u64 | Number of cells |

### Rules

- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- The cells follow each other from `offset`, 2048 bytes each.
- `offset` + 2048 * `count` is at most `size`.

## Type `CellIndexList`

A list of cell indices (`CellIndex`).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Offset of the first index from the buffer start |
| 16 | `count` | u64 | Number of indices |

### Rules

- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- The indices follow each other from `offset`, each a u64.
- `offset` + 8 * `count` is at most `size`.

## Type `CommitmentIndexList`

A list of commitment indices (`CommitmentIndex`).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Offset of the first index from the buffer start |
| 16 | `count` | u64 | Number of indices |

### Rules

- The rules of `CellIndexList`.

## Type `CellChallengeRequest`

The inputs of `crypto_kzg_cell_challenge`, by address.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `m` | u64 | The number of commitments |
| 8 | `commitments` | u64 | The address of m addresses, each of a `KzgCommitment` |
| 16 | `n` | u64 | The number of cells |
| 24 | `commitment_indices` | u64 | The address of n u64 values |
| 32 | `cell_indices` | u64 | The address of n u64 values |
| 40 | `cells` | u64 | The address of n `Cell` values |
| 48 | `proofs` | u64 | The address of n `KzgProof` values |

### Rules

- 56 bytes, at a multiple of 8, in the scratch of the function that builds it.
- It holds addresses, so it is not a portable value: it lives only during one call inside this library.

## Constant `CRYPTO_KZG_CELL_INDEX`

A cell index is 128 or more.

## Constant `CRYPTO_KZG_COMMITMENT_INDEX`

A commitment index is the number of commitments or more.

## Constant `CRYPTO_KZG_INDICES_NOT_ASCENDING`

The cell indices are not strictly ascending.

## Constant `CRYPTO_KZG_NOT_ENOUGH_CELLS`

Fewer than 64 cells, half of an extended blob.

## Constant `CRYPTO_KZG_TOO_MANY_CELLS`

More than 128 cells.

## Test vectors

- cryptography-specs v0.3.0, `tests/cryptography/kzg`: the handlers `compute_cells`, `compute_cells_and_kzg_proofs`, `verify_cell_kzg_proof_batch`, `recover_cells_and_kzg_proofs` and `compute_verify_cell_kzg_proof_batch_challenge`
  - File: `tests/cryptography/kzg/SHA256SUMS` at commit `bb6dfe55198243682bc2eaf94611af2dbce1be6f`, SHA-256 `11341d6864faaeec2302c12b1ac5bb215c7757b5fbd6e6e2eb69ff496b19bc71`, which pins each case file.
  - A case whose inputs have the wrong number of bytes is left out: the types here have fixed sizes.
  - The trusted setup is the one of [kzg.md](kzg.md#test-vectors).

## Results

<!-- CI generates the tick table for each function here. -->

### `crypto_kzg_compute_cells`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_compute_cells_and_kzg_proofs`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_verify_cell_kzg_proof_batch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_kzg_recover_cells_and_kzg_proofs`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fft`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_shift_vals`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_coset_fft`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_eval_to_coeff`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_extended_cells`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_g1_fft`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_fk20`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_cell_challenge`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_check_cell_indices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_kzg_interpolate`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
