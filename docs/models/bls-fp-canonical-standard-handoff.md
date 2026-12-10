# Staged Fp canonical conversion

The staged private entry takes (a, result), requires a canonical 48-byte Montgomery
input and a separate 48-byte output, and returns CRYPTO_OK. It calls the staged
multiplier on (a, stack-resident one, result). Separate equal roots compile
for ARM64, RV64, x86 baseline, and x86 ADX; the linked-image checker covers
seven baseline and six accelerated profiles. Exact-producer replay and external
statement selection remain pending.

## Direct incoming legacy callers

- `crypto_bls_fp_to_bytes` converts into a 48-byte stack temporary before
  storing the big-endian output. Migration must pass (a, temporary), check or
  propagate status and preserve its own output/input alias contract.
- `crypto_bls_fp_sign_bit` converts into a 48-byte stack temporary and compares
  the canonical value against p minus itself before storing the result.
  Migration has the same argument and status requirements.
- `crypto_bls_fp2_sgn0` converts each of the two input coefficients in turn
  into the same 48-byte stack temporary. Each call must pass the appropriate
  coefficient first and temporary second, and handle status before reusing it.

These callers' temporary output is separate from their input under their
existing stack separation obligations. Their enclosing call contracts, stack
bounds, frame/access proofs, linked-code bindings, and permitted aliasing must
be revisited when they migrate. The old entry and callers remain unchanged.
