# BLS Fp exponentiation and caller migration

The private `crypto_bls_fp_pow(base, exponent, result)` takes an 8-byte aligned, 48-byte canonical Montgomery base, a public 48-byte little-endian exponent, and a separate 48-byte output. The two input ranges may overlap. It returns `CRYPTO_OK`. Table generation and window operations call the actual `crypto_bls_fp_mul_standard` with output disjoint from both inputs. After precomputation the already-read table slot zero supplies scratch; nonzero-digit products never select that slot. Four alternating accumulator and slot-zero squares return the accumulator to its original slot.

The former entry is retired as inert padding with no callable symbol. The canonical entry is appended after the previously integrated routines. Its own stack remains 880 bytes on x86-64 including the return address, 912 bytes on ARM64, and 928 bytes on RISC-V. Including multiplication, the complete bounds are 944, 944, and 1008 bytes respectively; the x86-64 bound includes its incoming return slot.

The direct callers were migrated on each ISA:

- `crypto_bls_fp_inverse` passes its disjoint input and output with the linked fixed p-2 exponent. Its own frame is unchanged.
- `crypto_bls_fp_sqrt` passes its input and local `FS_C` with the linked fixed exponent. Those buffers are disjoint even when its own input and output alias. Its validation and final copy are preserved and its own frame is unchanged.
- `crypto_bls_fp2_sqrt` passes local `Q2_T` at offset 48 as base and `Q2_S` at offset 0 or `Q2_C0` at offset 96 as result, with a linked exponent. Both pairs are disjoint; no extra local scratch is required.

The callers existing legacy receipts do not certify their migrated call sites. They must fail closed until their own instruction, resource, and transitive stack proofs are updated. No selected current strict root depends on those archived receipts.

The image checker binds seven baseline and six accelerated profiles to the archived object, linked target and available runner, including every multiplication call and both Montgomery-one reads. The generated images record baseline and ADX instructions. The four architecture-specific `equal` roots establish the reference result, memory and ABI guarantees, status, and public-exponent trace property against the bound staged multiplication; the RISC-V execution conclusion is checked against the composed Sail schedule. Selected-manifest, axiom, fresh-kernel and native-vector evidence is recorded separately by the verification gate.
