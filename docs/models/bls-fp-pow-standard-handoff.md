# Staged BLS Fp exponentiation and caller migration

The separate private `crypto_bls_fp_pow(base, exponent, result)` has an 8-byte aligned 48-byte canonical Montgomery base, a public 48-byte little-endian exponent, and a separate 48-byte output. Input ranges may overlap. It returns `CRYPTO_OK`. Its table-generation products and window operations call the actual `crypto_bls_fp_mul_standard` with output disjoint from both inputs. The already-read table slot zero supplies scratch after precomputation; nonzero-digit products never select that slot. Four alternating accumulator/slot-zero squares return the accumulator to its original slot. The legacy body and all its callers remain untouched.

Direct caller audit, identical on each ISA:

- `crypto_bls_fp_inverse`: passes its input as base, a linked fixed p-2 exponent, and its output as result. Its documented disjoint input/output meets the staged contract. Reorder arguments; its pre-existing status write may remain or forward the callee status. Its existing own frame is unchanged.
- `crypto_bls_fp_sqrt`: passes its input as base, a linked fixed exponent, and local `FS_C` as result. These are disjoint even when the sqrt caller aliases its own output and input. Reorder arguments and preserve its validation and final copy. Its own frame is unchanged.
- `crypto_bls_fp2_sqrt`: the two calls pass local `Q2_T` at offset 48 as base and `Q2_S` at offset 0 or `Q2_C0` at offset 96 as result, with a linked exponent. Both pairs are disjoint. Reorder each call; no extra local scratch is required.

All migration must update caller code bindings, checked call-site/ABI proofs, resource and transitive stack bounds, and linked artifacts before retiring the old entry. The new exponentiation body keeps the same own stack as the legacy body; standard multiply adds at most 64 bytes on x86-64 including its return slot, 32 on ARM64, and 80 on RISC-V. Thus cumulative stack is 944, 944 and 1008 bytes respectively including the x86-64 incoming return slot. Recompute complete caller paths after migration. Check their standard multiplication dependencies separately; this audit does not certify other calls.

The power entry is staged only: its proof, semantic pin, axiom audit, fresh Lean replay and migration remain outstanding. Do not register it as verified or retire the legacy entry on the basis of vectors.

The staged image checker binds all seven baseline and six accelerated profiles to the exact archived object, linked target and available runner, including every multiplication call and both literal reads. The generated image records baseline and ADX instructions. This artifact check does not prove the execution or establish a baseline claim.

Lean support checks cover the ARM wrapper decode and control-flow layout, baseline and ADX x86 decode and layout, RV64 operand forms, and a generated Sail RV64 decode correspondence. They do not establish execution, reference equivalence, memory safety, status, ABI or trace confidentiality.
