# Retired Fp canonical conversion

The canonical symbol now uses (a, result), returns CRYPTO_OK, and calls the
staged multiplier with (a, a stack-resident one, result). Its input and output
are separate 48-byte aligned regions. The legacy implementation has been
removed and the old canonical receipt is invalid for this image.

Direct callers `crypto_bls_fp_to_bytes`, `crypto_bls_fp_sign_bit`, and both
sites in `crypto_bls_fp2_sgn0` now pass their existing stack temporary as the
second argument. They may ignore the status because the only supported valid
call returns CRYPTO_OK. Their own legacy proof roots and linked-image receipts
are stale and must not be reported as covering these migrated calls. Their
scratch disjointness and enclosing alias obligations must be re-established.
The parser is untouched. The G1Double staged symbol remains after staged Mul.

The ARM64, RV64, x86 baseline, and x86 ADX equality roots cover the actual
canonical wrapper. Linked-image and fresh-kernel checks are needed on the
exact selected producer before claiming a final receipt.
