# BLS signatures

Keys, signing, checking and aggregation.

## Contents

### Functions

- [`crypto_bls_sk_to_pk`](#function-crypto_bls_sk_to_pk): writes the public key of a secret key.
- [`crypto_bls_sign`](#function-crypto_bls_sign): signs a message.
- [`crypto_bls_verify`](#function-crypto_bls_verify): checks a signature of a message.
- [`crypto_bls_aggregate`](#function-crypto_bls_aggregate): adds signatures.
- [`crypto_bls_fast_aggregate_verify`](#function-crypto_bls_fast_aggregate_verify): checks one signature of one message by several keys.
- [`crypto_bls_key_validate`](#function-crypto_bls_key_validate): checks a public key.
- [`crypto_bls_eth_aggregate_pubkeys`](#function-crypto_bls_eth_aggregate_pubkeys): adds public keys.
- [`crypto_bls_eth_fast_aggregate_verify`](#function-crypto_bls_eth_fast_aggregate_verify): the fast aggregate check of Ethereum.
- [`crypto_bls_fast_aggregate_verify_cached`](#function-crypto_bls_fast_aggregate_verify_cached): checks one signature by the keys at several indices, with a cache of checked keys.
- [`crypto_bls_key_cache_fill`](#function-crypto_bls_key_cache_fill): writes the entries of a range of indices of a cache of checked keys.
- [`crypto_bls_secret_key`](#function-crypto_bls_secret_key): reads a secret key as a number.
- [`crypto_bls_key_validate_point`](#function-crypto_bls_key_validate_point): decompresses and checks a public key.
- [`crypto_bls_aggregate_keys`](#function-crypto_bls_aggregate_keys): adds checked public keys.
- [`crypto_bls_core_verify`](#function-crypto_bls_core_verify): checks a signature without the scratch check.
- [`crypto_bls_core_verify_point`](#function-crypto_bls_core_verify_point): checks a signature against a point of G1.
- [`crypto_bls_fast_verify`](#function-crypto_bls_fast_verify): checks one signature by several keys without the scratch check.

### Types

- [`BlsSecretKey`](#type-blssecretkey): a secret key.
- [`BlsPublicKey`](#type-blspublickey): a compressed point of G1.
- [`BlsSignature`](#type-blssignature): a compressed point of G2.
- [`BlsPublicKeyList`](#type-blspublickeylist): a list of public keys.
- [`BlsSignatureList`](#type-blssignaturelist): a list of signatures.
- [`BlsIndexList`](#type-blsindexlist): a list of key indices.
- [`BlsKeyCache`](#type-blskeycache): the checked keys of each index.
- [`BlsKeyEntry`](#type-blskeyentry): one entry of a `BlsKeyCache`.
- [`BlsScratch`](#type-blsscratch): the workspace of the hash and the pairing.

### Constants

- [`CRYPTO_BLS_SCRATCH`](#constant-crypto_bls_scratch): the fixed part of a `BlsScratch`.
- [`CRYPTO_INVALID_SIGNATURE`](#constant-crypto_invalid_signature): a signature does not decode.
- [`CRYPTO_EMPTY_LIST`](#constant-crypto_empty_list): a list has no entry.

## Spec

- Document: [cryptography-specs v0.3.0](https://github.com/ethereum/cryptography-specs/blob/bb6dfe55198243682bc2eaf94611af2dbce1be6f/EthLib/Cryptography/Bls/Signatures.lean), commit `bb6dfe55198243682bc2eaf94611af2dbce1be6f`.
- Section: `EthLib/Cryptography/Bls/Signatures.lean`.
- It follows the proof of possession scheme of [draft-irtf-cfrg-bls-signature-04](https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04), sections 2.3 to 2.8 and 3.3, with the ciphersuite `BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_`, and adds the Ethereum functions `ethAggregatePubkeys` and `ethFastAggregateVerify`.
- DST: the 43 bytes `BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_`, the message tag of the ciphersuite.
- The points, the pairing and the encodings are in [bls12-381.md](bls12-381.md); the hash to G2 is in [hash-to-curve.md](hash-to-curve.md).
- `crypto_bls_fast_aggregate_verify_cached` is a custom function (ARCHITECTURE.md section 5): functionally equivalent to `fastAggregateVerify`, and to `verify` with one index.
- Use: [consensus-specs](https://github.com/ethereum/consensus-specs/tree/313cbfe561517a81eb11607fea7c6985e562eaa9/specs) `313cbfe` calls `bls.Sign`, `bls.Verify`, `bls.Aggregate`, `bls.FastAggregateVerify`, `bls.KeyValidate`, `eth_aggregate_pubkeys` and `eth_fast_aggregate_verify`.
- Use: a validator client checks that the public key of a keystore is the one of its secret key, with `SkToPk`.
- The spec does not run in constant time. For `crypto_bls_sign` and `crypto_bls_sk_to_pk`, the return status reveals whether the key is valid. The instruction trace may depend on this public validity decision.

## Function `crypto_bls_sk_to_pk`

Writes the public key SK * P of a secret key, with P the generator of G1 (`skToPk`).

### Signature

```
crypto_bls_sk_to_pk(secret_key, public_key) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `secret_key` | input | `BlsSecretKey` |
| `public_key` | output | `BlsPublicKey` |

### Returns

- `CRYPTO_OK`: `public_key` holds the key.
- `CRYPTO_INVALID_PRIVATE_KEY`: the secret key is 0, or r or more. Nothing is written.

### Caller must

- Keep `public_key` apart from `secret_key`.
- Provide the readable 32-byte key, a writable 48-byte destination and the ABI-aligned stack space listed below.

### Function does

- Reads SK as a 32-byte big-endian number.
- Writes the compressed SK * P.

### Function never

- Reads more than `secret_key`.
- Writes more than `public_key` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 2272 bytes on x86-64 (return address included), 2368 bytes on ARM64, 2480 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `crypto_bls_sk_to_pk` (`_crypto_bls_sk_to_pk` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `secret_key`, `public_key`.

### Reference

The [Lean reference](../../lean/Reference/BlsSkToPk.lean) uses EthLib [SecretKey.fromBytes and skToPk](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Signatures.lean). The key must represent an integer from 1 through r − 1. A failed parse returns status 4 and leaves all 48 destination bytes unchanged.

### Proofs

The [equal declarations](../../lean/Proofs/BlsSkToPkEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedBlsSkToPk.lean) cover all seven targets and six accelerated profiles. The [linked image check](../../tests/runner/check_bls_sk_to_pk_linked_images.py) binds the calls to secret key parsing, G1 multiplication and compression, the generator, Montgomery one and the RISC-V fetch suffix. The loader must preserve the linked bytes and their relative placement. For fixed public addresses, return link, profile and key validity, the instruction and memory-access traces agree.

## Function `crypto_bls_sign`

Signs a message: the compressed SK * H(message), with H the hash to G2 under the DST (`sign`, `coreSign`).

### Signature

```
crypto_bls_sign(secret_key, message, scratch, signature) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `secret_key` | input | `BlsSecretKey` |
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `scratch` | scratch | `BlsScratch` |
| `signature` | output | `BlsSignature` |

### Returns

- `CRYPTO_OK`: `signature` holds the signature.
- `CRYPTO_INVALID_PRIVATE_KEY`: the secret key is 0, or r or more. Nothing is written.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_BLS_SCRATCH` + `count` of `message` bytes. Nothing is written.
- `CRYPTO_INVALID_ENCODING` from the point worker preserves the signature output.

### Caller must

- Pass a valid `ByteList` in `message`. The message is public. Its length plus 67 and the tagged signature DST length must total less than 2^61 bytes.
- Set the `size` field of `scratch` to its buffer size.
- Keep `scratch` and `signature` apart from each other and from the inputs.

### Function does

- Checks the secret key, then `scratch`.
- Hashes the message to G2 with `crypto_bls_hash_to_g2` and the DST.
- Keeps the hash point in the first 288 bytes of the scratch payload. Reuses the next 288 bytes of hash workspace for the separate result of `crypto_bls_g2_mul` and compresses that result into `signature`.

### Function never

- Reads more than `secret_key`, the `ByteList` header and its `count` bytes, and the `size` field of `scratch`.
- Writes more than `scratch`, `signature` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Effects

- Treat the scratch payload as secret after the call. It can contain message data, hash intermediates and the uncompressed product.

### Proofs

- **equal** checks [the signing contract](../../tests/runner/lean/ExpectedBlsSignStandard.lean) against [EthLib signExport](../../lean/Reference/BlsSign.lean). The public trace may depend on key validity. For the same public inputs and validity decision, the proof pairs the entire instruction and access trace across different keys.
- Invalid keys take priority over short scratch. Both paths preserve scratch and the output. On success the signature occupies 96 bytes. The proof uses 8192 bytes plus the message length as sufficient capacity.
- The caller provides aligned inputs, an accurate size header and exclusive output, scratch and stack. The loader supplies the checked code, signature DST, field constants and target features. Concurrent calls must respect those borrows. RISC-V assumes the [scalar Sail board](../../lean/Models/RISCV64SailBoard.lean) and two executable bytes past the compressed return.
- The [bounds](../../lean/verification-scope.json) cover the parser, hash-to-point worker, scalar multiplication and compression. The stack footprints including callees are 2912 bytes on x86-64 with the return address, 3136 on ARM64 and 3232 on RISC-V.

### Limits

- Stack: 4096 bytes on all three ISAs (incoming x86-64 return address included), callees included.

### ABI

- Role: L2.
- Symbol: `crypto_bls_sign` (`_crypto_bls_sign` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `secret_key`, `message`, `scratch`, `signature`.

## Function `crypto_bls_verify`

Checks a signature of a message against a public key (`verify`, `coreVerify`).

### Signature

```
crypto_bls_verify(public_key, message, signature, scratch, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `public_key` | input | `BlsPublicKey` |
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `signature` | input | `BlsSignature` |
| `scratch` | scratch | `BlsScratch` |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Returns

- `CRYPTO_OK`: `valid` holds 1 or 0.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_BLS_SCRATCH` + `count` of `message` bytes. The scratch buffer and `valid` are unchanged.

### Caller must

- Supply a valid `ByteList` in `message`. Its byte count plus 67 and the tagged signature DST length must total less than 2^61.
- Provide 48 public key bytes and 96 signature bytes. Either encoding may be malformed.
- Provide an eight-byte `valid` output and at least the eight-byte scratch header. Set `size` to the actual accessible scratch size. The contents after the header may be arbitrary.
- Align the buffers to eight bytes. Keep the output, scratch and stack exclusive and disjoint from one another and the inputs.

### Function does

- Checks the scratch size before writing any output. A size of 8192 plus the message count suffices.
- On sufficient space passes the scratch payload after the header to `crypto_bls_core_verify`. The core verifier checks the encodings and group membership and uses the signature DST for hashing.
- Writes 1 if verification succeeds and 0 otherwise. Invalid encodings and rejected signatures return `CRYPTO_OK` with a zero result.

### Function never

- Writes to the input buffers or the scratch size header.
- Writes to scratch or `valid` on the short-buffer path.
- Retains a caller pointer or makes an OS call.

### Effects

- The key, signature, message and buffer lengths are public. The scratch payload may contain intermediate values on success.

### Limits

- Including callees, the stack bound is 3840 bytes on x86-64 including the incoming return address, 4064 on ARM64 and 4192 on RISC-V.

### ABI

- Role: L2.
- Symbol: `crypto_bls_verify` (`_crypto_bls_verify` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `public_key`, `message`, `signature`, `scratch`, `valid`.

### Reference

The [Lean adapter](../../lean/Reference/BlsVerify.lean) calls [EthLib verify](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Signatures.lean) and specifies both scratch-capacity outcomes.

### Proofs

- **equal** checks the [expected statement](../../tests/runner/lean/ExpectedBlsVerifyStandard.lean) for the [registered targets and step bounds](../../lean/verification-scope.json). A short buffer takes 21 instructions on ARM64, 20 on x86-64 and 35 on RISC-V. Otherwise the wrapper adds 23, 22 and 37 instructions respectively to the core verification bound.
- The external caller supplies the declared buffers, permissions and stack. Concurrent callers must respect those borrows. The loader supplies the checked wrapper and [core verifier](#function-crypto_bls_core_verify), their literals and target features. The RISC-V proof uses the [scalar Sail board](../../lean/Models/RISCV64SailBoard.lean) and the two executable bytes following the compressed return.

## Function `crypto_bls_aggregate`

Writes the compressed sum of the signature points (`aggregate`).

### Signature

```
crypto_bls_aggregate(signatures, signature) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `signatures` | input | `BlsSignatureList` |
| `signature` | output | `BlsSignature` |

### Returns

- `CRYPTO_OK`: `signature` holds the sum.
- `CRYPTO_EMPTY_LIST`: `signatures` has no entry. Nothing is written.
- `CRYPTO_INVALID_SIGNATURE`: an entry does not decompress to a point of the curve. Nothing is written.

### Caller must

- Pass a well formed `BlsSignatureList`. It is not checked.
- Keep `signature` apart from `signatures`.

### Function does

- Decompresses each entry in order. Starts at the point at infinity and alternates between two accumulator buffers so each addition has a separate output.
- Does not check that a point lies in the subgroup, as the spec says.

### Function never

- Reads more than the list header and its `count` entries.
- Writes more than `signature` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Proofs

- **equal** — The [expected statement](../../tests/runner/lean/ExpectedBlsAggregateStandard.lean) checks the compressed result against [EthLib signature aggregation](../../lean/Reference/BlsAggregate.lean), unchanged output on failure, ABI restoration and the instruction bound for each [profile](../../lean/verification-scope.json).

### Limits

- Stack: 3392 bytes on x86-64 (return address included), 3552 bytes on ARM64, 3600 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `crypto_bls_aggregate` (`_crypto_bls_aggregate` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `signatures`, `signature`.

## Function `crypto_bls_fast_aggregate_verify`

Checks one signature of one message against the sum of several public keys (`fastAggregateVerify`).

### Signature

```
crypto_bls_fast_aggregate_verify(public_keys, message, signature, scratch, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `public_keys` | input | `BlsPublicKeyList` |
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `signature` | input | `BlsSignature` |
| `scratch` | scratch | `BlsScratch` |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Returns

- `CRYPTO_OK`: `valid` holds 1 or 0.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_BLS_SCRATCH` + `count` of `message` bytes. Nothing is written.

### Caller must

- Pass a well formed `BlsPublicKeyList` and a valid `ByteList` in `message`. They are not checked.
- Set the `size` field of `scratch` to its buffer size.
- Keep `scratch` and `valid` apart from each other and from the inputs.
- Check a proof of possession of each key before it uses the key here: the scheme is safe from rogue keys only then (draft section 3.3).

### Function does

- Checks `scratch` first.
- Writes 0 when the list is empty or a key fails `crypto_bls_key_validate`.
- Adds the key points, compresses the sum, and writes the result of `crypto_bls_verify` for that key, the message and the signature.

### Function never

- Reads more than the list header and its `count` entries, `signature`, the `ByteList` header and its `count` bytes, and the `size` field of `scratch`.
- Writes more than `scratch`, `valid` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 4096 bytes on x86-64 (return address included), 4352 bytes on ARM64, 4496 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `crypto_bls_fast_aggregate_verify` (`_crypto_bls_fast_aggregate_verify` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `public_keys`, `message`, `signature`, `scratch`, `valid`.

### Reference

[EthLib `fastAggregateVerify`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Signatures.lean) defines the verdict. The [adapter](../../lean/Reference/BlsFastAggregateVerify.lean) uses the list in its original order.

### Proofs

- The [ARM64](../../lean/Proofs/BlsFastAggregateVerify/ARMEqual.lean), [x86-64](../../lean/Proofs/BlsFastAggregateVerify/X86Equal.lean) and [RISC-V](../../lean/Proofs/BlsFastAggregateVerify/RISCVEqual.lean) proofs check the capacity gate and the linked call to `crypto_bls_fast_verify`. Insufficient scratch preserves the entire scratch region and the previous verdict.
- The [expected statements](../../tests/runner/lean/ExpectedBlsFastAggregateVerifyStandard.lean) check the verdict, memory frame, stack, ABI and [step bounds](../../lean/verification-scope.json). The bounds use the list count and the SHA-256 work for the message.
- Keys, message and signature are public for the trace comparison. The caller must respect the shared inputs and exclusive work, output and stack throughout execution. The loader must supply the linked code, constants, permissions and target features. RISC-V uses the scalar Sail board with two executable bytes after the compressed return.

## Function `crypto_bls_key_validate`

Checks a public key, as `KeyValidate` of the draft section 2.5 says (`keyValidate`).

### Signature

```
crypto_bls_key_validate(public_key, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `public_key` | input | `BlsPublicKey` |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Returns

- `CRYPTO_OK`: `valid` holds 1 or 0.

### Caller must

- Supply 48 readable input bytes and 8 writable output bytes, both aligned to 8 bytes.
- Keep the output disjoint from the input, the work stack, linked instructions and readable constants. Keep the work stack disjoint from the input, linked instructions and constants.
- Supply a readable and writable work stack with the listed footprint and the core ABI alignment.
- Supply a readable return-address slot on x86-64 and an aligned return address in the link register on ARM64 and RV64.
- Load the linked instructions and readable literals at their bound addresses. RV64 requires the fetch suffixes and borrowed storage in Sail RAM.
- On x86-64, grant execute access to linked instructions and data-read access to the input, work stack, return-address slot and literals. The result slot requires only write access.
- Establish BMI2 and ADX before entering the accelerated x86-64 archive.

### Function does

- Calls `crypto_bls_key_validate_point` with an internal stack buffer for the staged point.
- Writes eight little-endian bytes encoding 1 if the point check succeeds or 0 for any rejection.
- Returns status 0 in the full ABI return register.
- Restores the stack pointer and the registers required by the core ABI.
- Bases the instruction and address trace on the public key and public call addresses.

### Function never

- Reads outside the input, work stack, return storage, linked instructions and constants.
- Uses the output's previous contents.
- Writes outside the output and work stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 2,720 bytes on x86-64, including the return address, 2,880 bytes on ARM64 and 3,024 bytes on RV64, including callees.

### Proofs

- `equal` binds the linked wrapper and its qualified point-validation callee to EthLib `G1.keyValidate` for every 48-byte input. It checks the full return register and all eight result bytes, including every rejection.
- The proof checks the serial memory frame, the scheduled caller-owned memory frame, and paired instruction-access traces and costs. It covers all thirteen linked profiles, including the six accelerated archives.
- The ABI proof covers ARM64 x18, SIMD registers, FPSR, TPIDR_EL0 and arbitrary FPCR. RV64 retires the linked instructions in Sail, including the final compressed return's fetch suffix, and preserves gp, tp and system registers.

### ABI

- Role: L2.
- Symbol: `crypto_bls_key_validate` (`_crypto_bls_key_validate` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `public_key`, `valid`.

### Reference

- [`G1.keyValidate` in EthLib](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Compress.lean#L152)
- [Lean reference for the core ABI](../../lean/Reference/BlsKeyValidate.lean)

## Function `crypto_bls_eth_aggregate_pubkeys`

Writes the compressed sum of public keys that each pass `KeyValidate` (`ethAggregatePubkeys`).

### Signature

```
crypto_bls_eth_aggregate_pubkeys(public_keys, public_key) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `public_keys` | input | `BlsPublicKeyList` |
| `public_key` | output | `BlsPublicKey` |

### Returns

- `CRYPTO_OK`: `public_key` holds the sum.
- `CRYPTO_EMPTY_LIST`: `public_keys` has no entry. Nothing is written.
- `CRYPTO_INVALID_PUBLIC_KEY`: a key fails `crypto_bls_key_validate`. Nothing is written.

### Caller must

- Pass a well formed `BlsPublicKeyList`. It is not checked.
- Keep `public_key` apart from `public_keys`.

### Function does

- Validates and adds the keys in order, from the point at infinity.
- Writes the point at infinity encoding when the sum is that point.

### Function never

- Reads more than the list header and its `count` entries.
- Writes more than `public_key` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 3216 bytes on x86-64 (return address included), 3408 bytes on ARM64, 3520 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `crypto_bls_eth_aggregate_pubkeys` (`_crypto_bls_eth_aggregate_pubkeys` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `public_keys`, `public_key`.

### Reference

[The Lean reference](../../lean/Reference/BlsEthAggregatePubkeys.lean) calls EthLib `Signatures.ethAggregatePubkeys` at `784bccaf1632af158cbe8fd7c056137cfd6c47b8`. The empty list returns status 9. An invalid key returns status 5. Both failures preserve every output byte.

### Proofs

The [`equal` declarations](../../lean/Proofs/BlsEthAggregatePubkeysEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedBlsEthAggregatePubkeys.lean) cover seven targets and six accelerated profiles. The [linked image check](../../tests/runner/check_bls_eth_aggregate_pubkeys_linked_images.py) binds the wrapper, key aggregation, G1 compression and the RISC-V fetch suffix. The loader must preserve these bytes and their relative addresses. At fixed public keys, header, addresses, return link and profile, paired calls have identical instruction and memory-access traces.

## Function `crypto_bls_eth_fast_aggregate_verify`

The fast aggregate check of Ethereum: an empty key list passes exactly with the signature of the point at infinity (`ethFastAggregateVerify`).

### Signature

```
crypto_bls_eth_fast_aggregate_verify(public_keys, message, signature, scratch, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `public_keys` | input | `BlsPublicKeyList` |
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `signature` | input | `BlsSignature` |
| `scratch` | scratch | `BlsScratch` |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Returns

- `CRYPTO_OK`: `valid` holds 1 or 0.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_BLS_SCRATCH` + `count` of `message` bytes. Nothing is written.

### Caller must

- Meet the conditions of `crypto_bls_fast_aggregate_verify`.

### Function does

- Checks `scratch` first.
- With no key: writes 1 when the signature is the byte 0xC0 followed by 95 zero bytes, else 0.
- With keys: writes the result of `crypto_bls_fast_aggregate_verify`.

### Function never

- Reads more than the list header and its `count` entries, `signature`, the `ByteList` header and its `count` bytes, and the `size` field of `scratch`.
- Writes more than `scratch`, `valid` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 4096 bytes on x86-64 (return address included), 4352 bytes on ARM64, 4496 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `crypto_bls_eth_fast_aggregate_verify` (`_crypto_bls_eth_fast_aggregate_verify` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `public_keys`, `message`, `signature`, `scratch`, `valid`.

### Reference

[EthLib `ethFastAggregateVerify`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Signatures.lean) defines the verdict. The [adapter](../../lean/Reference/BlsEthFastAggregateVerify.lean) preserves key order.

### Proofs

- The [ARM64](../../lean/Proofs/BlsEthFastAggregateVerify/ARMEqual.lean), [x86-64](../../lean/Proofs/BlsEthFastAggregateVerify/X86Equal.lean) and [RISC-V](../../lean/Proofs/BlsEthFastAggregateVerify/RISCVEqual.lean) proofs cover the capacity check, the empty-list comparison with the G2 infinity encoding, and the call to `crypto_bls_fast_verify` for a nonempty list. Insufficient scratch preserves the scratch region and verdict.
- The [expected statements](../../tests/runner/lean/ExpectedBlsEthFastAggregateVerifyStandard.lean) check the verdict, memory frame, stack, ABI and [instruction bounds](../../lean/verification-scope.json) for each path.
- The trace comparison treats keys, message and signature as public. The caller maintains shared inputs and exclusive work, output and stack. The loader supplies linked code, constants, permissions and target features. The RISC-V scalar Sail model fetches two additional executable bytes after the compressed return.

## Function `crypto_bls_fast_aggregate_verify_cached`

Checks one signature of one message against the sum of the keys at several indices, with a cache of checked keys.

### Signature

```
crypto_bls_fast_aggregate_verify_cached(keys, indices, cache, message, signature, scratch, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | input | Key i: the `BlsPublicKey` at `keys` + i * `key_stride` of `cache` |
| `indices` | input | `BlsIndexList` |
| `cache` | state | `BlsKeyCache` |
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `signature` | input | `BlsSignature` |
| `scratch` | scratch | `BlsScratch` |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Returns

- `CRYPTO_OK`: `valid` holds 1 or 0.
- `CRYPTO_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_BLS_SCRATCH` + `count` of `message` bytes. Nothing is written.

### Caller must

- Pass a well formed `BlsIndexList` and `BlsKeyCache`, and a valid `ByteList` in `message`. They are not checked.
- Hold key i at `keys` for each index i of `indices` below `count` of `cache`, with `keys` at a multiple of 8.
- Start each entry of `cache` with status 0. After that, only this function and `crypto_bls_key_cache_fill` write the entries.
- Not pass one `cache` to two calls at the same time, but calls of `crypto_bls_key_cache_fill` as that function allows, and calls of this function that read only: in each, the entry of every index below `count` of `cache` has a status other than 0 and the same 48 bytes of key, and no call writes those entries meanwhile.
- Set the `size` field of `scratch` to its buffer size.
- Keep `cache`, `scratch` and `valid` apart from each other and from the inputs.
- Check a proof of possession of each key before it uses the key here: the scheme is safe from rogue keys only then (draft section 3.3).

### Function does

- Writes the result of `crypto_bls_fast_aggregate_verify` for the keys of the indices, in order, the message and the signature. With one index, that is the result of `crypto_bls_verify` for its key.
- Checks `scratch` first.
- Writes 0 when `indices` is empty, or an index is at or past `count` of `cache`.
- Takes the point of a key from the entry of its index when the entry's status is not 0 and its key is the same 48 bytes. Else checks the key with `crypto_bls_key_validate_point` and writes the entry: status 1 with the key and its point, or status 2 with the key.
- Writes no entry when the entry of every index below `count` of `cache` has a status other than 0 and the same 48 bytes of key.
- Writes 0 for a key of status 2.
- On x86-64 and ARM64, before it takes a key, gives the CPU a prefetch hint (`prefetcht0`, `prfm`) for the key and the entry of the next index, when that index is below `count` of `cache`. A hint reads and writes nothing.
- Adds the points with `crypto_bls_g1_add_affine`, and writes 0 when the sum is the point at infinity. Both points are public: the affine point comes from the validated public key or its matching cache entry, and the accumulator contains the previously validated public-key sum. The sum is the one `crypto_bls_g1_add` gives, coordinate for coordinate.
- Checks the signature against the sum as `crypto_bls_core_verify` does, without the compressed form and subgroup check of the sum: every point is in G1, so the sum is.

### Function never

- Reads more than the `indices` header and its `count` entries, key i and entry i for each index i read, the fixed fields of `cache`, `signature`, the `ByteList` header and its `count` bytes, and the `size` field of `scratch`.
- Writes more than the entries of the indices it reads, `scratch`, `valid` and its own stack.
- Changes the fixed fields of `cache`.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 4160 bytes on x86-64 (return address included), 4352 bytes on ARM64, 4480 bytes on RISC-V, callees included. The wrapper reserves 384, 384 and 400 bytes respectively, including the incoming return slot on x86-64. The deepest call is [point verification](#function-crypto_bls_core_verify_point).

### ABI

- Role: L3.
- Symbol: `crypto_bls_fast_aggregate_verify_cached` (`_crypto_bls_fast_aggregate_verify_cached` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `keys`, `indices`, `cache`, `message`, `signature`, `scratch`, `valid`.

### Reference

[Lean reference](../../lean/Reference/BlsFastAggregateVerifyCached.lean) selects the indexed keys in order, including duplicates, and calls EthLib `Signatures.fastAggregateVerify`. An out-of-range index gives a false verdict. The reference also specifies the cache update through the first rejected key.

### Proofs

- [`equal` expected statement](../../tests/runner/lean/ExpectedBlsFastAggregateVerifyCachedStandard.lean) for [ARM64](../../lean/Proofs/BlsFastAggregateVerifyCached/ARMEqual.lean), [x86-64](../../lean/Proofs/BlsFastAggregateVerifyCached/X86Equal.lean) and [RISC-V](../../lean/Proofs/BlsFastAggregateVerifyCached/RISCVEqual.lean). The proofs cover the scratch check, indexed traversal, cache hits and misses, rejection, the final verdict, and the linked calls to `crypto_bls_key_validate_point`, `crypto_bls_g1_add_affine` and `crypto_bls_core_verify_point`.
- The caller establishes the layout, cache history and access rules above. Paired executions agree on the selected keys, cache status-zero and hit decisions, message and signature. The loader establishes code and constant placement, CPU features and permissions. RISC-V uses the scalar Sail board and requires two executable bytes following the compressed return.

## Function `crypto_bls_key_cache_fill`

Writes the entries of a range of indices of a cache of checked keys, as `crypto_bls_fast_aggregate_verify_cached` writes them.

### Signature

```
crypto_bls_key_cache_fill(keys, first, count, cache) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | input | Key i: the `BlsPublicKey` at `keys` + i * `key_stride` of `cache` |
| `first` | input | Pointer to a little-endian u64 buffer: the first index |
| `count` | input | Pointer to a little-endian u64 buffer: the indices |
| `cache` | state | `BlsKeyCache` |

### Returns

- `CRYPTO_OK`, always.

### Caller must

- Pass readable, 8-byte aligned buffers for `first` and `count`, each holding one unsigned 64-bit integer.
- Pass a well formed `BlsKeyCache`. It is not checked.
- Hold key i at `keys` for each index i of the range below `count` of `cache`, with `keys` at a multiple of 8.
- Start each entry of `cache` with status 0, as for `crypto_bls_fast_aggregate_verify_cached`.
- Keep `cache` apart from `keys`, `first` and `count`.
- Run calls on one `cache` at the same time only when their ranges hold no index in common and no `crypto_bls_fast_aggregate_verify_cached` call that reads an entry of their ranges runs on it.
- Check a proof of possession of each key before it uses the key in a signature check (draft section 3.3).

### Function does

- For each index i from `first` to the lower of `first` + `count` and `count` of `cache` (a sum past 2^64 - 1 takes `count` of `cache`): when entry i has status 0, or its key is not the 48 bytes of key i, checks key i with `crypto_bls_key_validate_point` and writes the entry: status 1 with the key and its point, or status 2 with the key. An entry of status 1 or 2 with the same key stays.
- Each entry it writes is the entry `crypto_bls_fast_aggregate_verify_cached` writes for that key, byte for byte.

### Function never

- Reads more than key i and entry i for each index i of the range below `count` of `cache`, the fixed fields of `cache`, and the two index buffers.
- Writes more than the entries of the range and its own stack.
- Changes the fixed fields of `cache`.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 2720 bytes on x86-64 (return address included), 2880 bytes on ARM64, 3024 bytes on RISC-V, callees included.

### ABI

- Role: L3.
- Symbol: `crypto_bls_key_cache_fill` (`_crypto_bls_key_cache_fill` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `keys`, `first`, `count`, `cache`.

### Reference

[The Lean reference](../../lean/Reference/BlsKeyCacheFill.lean) uses EthLib `G1.keyValidatePoint` at `784bccaf1632af158cbe8fd7c056137cfd6c47b8` on a cache miss. It preserves a matching entry with nonzero status. A failed validation replaces the status and key but preserves both coordinates.

### Proofs

The [equal declarations](../../lean/Proofs/BlsKeyCacheFillEqual.lean) and [expected statements](../../tests/runner/lean/ExpectedBlsKeyCacheFill.lean) cover seven targets and six accelerated profiles. The [linked image check](../../tests/runner/check_bls_key_cache_fill_linked_images.py) binds the cache loop, validation callee and RISC-V fetch suffix. The loader must preserve these bytes and their relative addresses. The public trace inputs include addresses, range, layout, keys, entry tags and the stored keys of nonempty entries. The proof allows the point coordinates to differ.

## Function `crypto_bls_secret_key`

Reads a secret key as a number below r (`SecretKey.fromBytes`).

### Signature

```
crypto_bls_secret_key(secret_key, scalar) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `secret_key` | input | `BlsSecretKey` |
| `scalar` | output | [`Scalar`](bls12-381.md#type-scalar) |

### Returns

- `CRYPTO_OK`: `scalar` holds the number.
- `CRYPTO_INVALID_PRIVATE_KEY`: the number is 0, or r or more. Nothing is written.

### Caller must

- Lend disjoint 32-byte input and output buffers aligned to 8 bytes. Supply readable linked code and the scalar modulus.
- Treat argument and return addresses and the key-validation status as public. Keep the key and scalar bytes secret.

### Function does

- Reads the 32 big-endian bytes as four limbs. Checks both validity conditions before branching on the returned status.

### Function never

- Writes more than `scalar`.
- Makes an OS call.

### Reference

The pinned [EthLib parser](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Signatures.lean) checks the scalar range. The [Lean reference](../../lean/Reference/BlsSecretKey.lean) writes an accepted scalar in little-endian order.

### Proofs

The `equal` proofs cover the linked instructions, output bytes, return status, register preservation, memory permissions and paired traces for calls with the same validation status. The RV64 proof uses Sail instruction retirement. [ARM64](../../lean/Proofs/BlsSecretKey/ARMEqual.lean), [x86‑64](../../lean/Proofs/BlsSecretKey/X86Equal.lean), [RV64](../../lean/Proofs/BlsSecretKey/RISCVEqual.lean)

### Limits

- Stack of its own: 8 bytes on x86-64 (the return address), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_bls_secret_key`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `secret_key`, `scalar`.

## Function `crypto_bls_key_validate_point`

Decompresses a public key and checks it (`G1.keyValidatePoint`).

### Signature

```
crypto_bls_key_validate_point(public_key, point) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `public_key` | input | `BlsPublicKey` |
| `point` | output | [`G1Point`](bls12-381.md#type-g1point) |

### Returns

- `CRYPTO_OK` (0) writes the validated point in native Montgomery Jacobian format.
- `CRYPTO_INVALID_PUBLIC_KEY` (5) leaves all 144 output bytes unchanged. It covers malformed encodings, coordinates that do not decompress, infinity and points outside G1.

### Caller must

- Supply 48 readable input bytes and 144 writable output bytes, both aligned to 8 bytes. Keep the input, output and work stack disjoint.
- Supply the core ABI stack alignment, a valid return address and a readable and writable stack for the listed footprint. x86-64 supplies the return address in a readable stack slot. ARM64 and RV64 supply an aligned return address in the link register.
- Supply the linked executable instructions and readable literals at their bound addresses. Keep them disjoint from writable storage. RV64 requires the caller and callee fetch suffixes and borrowed storage in Sail RAM.

#### Reference

- [`G1.keyValidatePoint` in EthLib](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Compress.lean)
- [Lean reference for the core ABI](../../lean/Reference/BlsKeyValidatePoint.lean)

### Function does

- Decompresses the public key with `crypto_bls_g1_uncompress`, staging the point on the stack.
- Rejects infinity before calling `crypto_bls_g1_in_subgroup` on the staged point.
- Copies the staged coordinates after subgroup acceptance. Branches may depend on the public input bytes.

### Function never

- Reads outside the 48-byte input, linked instructions and literals, work stack, or return storage.
- Writes outside the work stack and the 144 output bytes.
- Keeps a pointer after returning.
- Makes an OS call.

### Limits

The limits include both callees and the x86-64 return-address slot.

| Profile | Stack limit | Modeled instruction bound |
|---|---:|---:|
| x86-64 baseline | 2,512 bytes | 11,691,566 |
| x86-64 BMI2/ADX | 2,512 bytes | 8,269,436 |
| ARM64 | 2,640 bytes | 8,559,317 |
| RV64GC | 2,768 bytes | 16,645,583 |

### ABI

- Role: L0.
- Symbol: `crypto_bls_key_validate_point` (`_crypto_bls_key_validate_point` on macOS), local to the BLS12-381 object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `public_key`, `point`.

### Proofs

The equality statements cover the linked caller and both child calls, the full status, the exact 144 output bytes on acceptance, the unchanged output on rejection, and bounded instruction traces under independently scheduled ambient memory. ARM64 includes platform register and FPCR preservation. RV64 retires the instructions in Sail.

- [Typed checks against the pinned EthLib key validator](../../tests/runner/lean/ExpectedBlsKeyValidatePoint.lean)
- [ARM64](../../lean/Proofs/BlsKeyValidatePoint/ARMEqual.lean)
- [ARM64 FPCR](../../lean/Proofs/BlsKeyValidatePoint/ARMFPCR.lean)
- [x86-64 baseline and BMI2/ADX](../../lean/Proofs/BlsKeyValidatePoint/X86Equal.lean)
- [RV64](../../lean/Proofs/BlsKeyValidatePoint/RISCVEqual.lean)

## Function `crypto_bls_aggregate_keys`

Adds public keys, each checked by `crypto_bls_key_validate_point`, from the point at infinity.

### Signature

```
crypto_bls_aggregate_keys(public_keys, point) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `public_keys` | input | `BlsPublicKeyList` |
| `point` | output | [`G1Point`](bls12-381.md#type-g1point) |

### Returns

- `CRYPTO_OK`: `point` holds the sum.
- `CRYPTO_EMPTY_LIST`: the list has no key. Nothing is written.
- `CRYPTO_INVALID_PUBLIC_KEY`: a key fails its check. Nothing is written.

### Caller must

- Pass a valid `BlsPublicKeyList`. It is not checked.
- Keep `point` apart from `public_keys`.

### Function does

- Stops at the first key that fails its check.
- Adds with `crypto_bls_g1_add_affine`: each checked public key has Z = 1, so its first 96 bytes are its affine (x, y), and the other input is the public accumulator of the previously checked keys. The sum is the one `crypto_bls_g1_add` gives, coordinate for coordinate.

### Function never

- Writes more than `point` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 496 bytes on x86-64 (return address included), 528 bytes on ARM64, 496 bytes on RISC-V.
- Stack including callees: 3008 bytes on x86-64 (return address included), 3168 bytes on ARM64, 3264 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_bls_aggregate_keys`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `public_keys`, `point`.

## Function `crypto_bls_core_verify`

Runs `coreVerify` with the DST, without the check of `crypto_bls_verify`.

### Signature

```
crypto_bls_core_verify(public_key, message, signature, work, valid) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `public_key` | input | `BlsPublicKey` |
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `signature` | input | `BlsSignature` |
| `work` | scratch | The `work` part of a `BlsScratch` |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Caller must

- Pass a valid `ByteList` in `message`. It is not checked.
- Pass `work` of at least `CRYPTO_BLS_SCRATCH` - 8 + `count` of `message` bytes.
- Keep `work` and `valid` apart from each other and from the inputs.

### Function does

- Writes 0 first.
- Stops if signature decompression fails, the decoded point R fails the G2 subgroup check or the key fails `crypto_bls_key_validate_point`.
- Hashes the message with `crypto_bls_hash_to_g2_point` and the DST, giving Q.
- Writes the result of `crypto_bls_pairing_check` on the pairs (P, R) and (-PK, Q), with P the generator of G1.

### Function never

- Reads more than `public_key`, `signature`, the `ByteList` header and its `count` bytes.
- Writes more than `work`, `valid` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_bls_core_verify`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `public_key`, `message`, `signature`, `work`, `valid`.

### Proofs

- The [expected statement](../../tests/runner/lean/ExpectedBlsCoreVerifyStandard.lean) proves that the eight-byte result is 1 exactly when pinned EthLib `coreVerify` accepts the input bytes with the signature DST. The [reference](../../lean/Reference/BlsCoreVerify.lean) covers malformed keys and signatures.
- The key, signature, message, pointers and return address are public. The timing proof covers early returns on decoding, subgroup and key validation failures. Initial scratch and output bytes may differ.
- The caller supplies eight-byte aligned buffers, a message within the SHA-256 length domain of `crypto_bls_hash_to_g2_point` for this DST and at least 8184 bytes of work plus the message length. The work area, output and working stack are exclusive. The inputs stay shared.
- The [bounds](../../lean/verification-scope.json) include all six calls. Stack use reaches 3968 bytes on ARM64, 4080 on RISC-V and 3776 on x86-64 including the shared incoming return slot. The loader supplies the bound code, literals and target features. The proof covers ARM64 FPCR preservation and the RISC-V scalar Sail board with two bytes of executable fetch padding.

## Function `crypto_bls_core_verify_point`

Runs `coreVerify` with the DST, with the key as a point of G1.

### Signature

```
crypto_bls_core_verify_point(point, message, signature, work, valid) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `point` | input | [`G1Point`](bls12-381.md#type-g1point) |
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `signature` | input | `BlsSignature` |
| `work` | scratch | The `work` part of a `BlsScratch` |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Caller must

- Pass a point of G1 that is not the point at infinity. It is not checked.
- Pass a valid `ByteList` in `message`. It is not checked.
- Pass `work` of at least `CRYPTO_BLS_SCRATCH` - 8 + `count` of `message` bytes.
- Keep `work` and `valid` apart from each other and from the inputs.

### Function does

- Writes 0 first.
- Stops when the signature does not decompress to a point R of G2 or R fails the subgroup check.
- Hashes the message with `crypto_bls_hash_to_g2_point` and the DST, giving Q.
- Writes the result of `crypto_bls_pairing_check` on the pairs (P, R) and (-point, Q), with P the generator of G1.

### Function never

- Reads more than `point`, `signature`, the `ByteList` header and its `count` bytes.
- Writes more than `work`, `valid` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_bls_core_verify_point`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `point`, `message`, `signature`, `work`, `valid`.

### Proofs

- The [expected statement](../../tests/runner/lean/ExpectedBlsCoreVerifyPointStandard.lean) proves the result for the [point reference](../../lean/Reference/BlsCoreVerifyPoint.lean). For every public key encoding that EthLib validates to the supplied point, the eight-byte result is 1 exactly when pinned EthLib `coreVerify` succeeds.
- The caller validates the key before entry. The key, signature, message, pointers and return address are public. The timing proof includes early exits on decompression and subgroup failure. Initial scratch and result bytes may differ.
- The caller supplies eight-byte aligned buffers and a message in the SHA-256 length domain of `crypto_bls_hash_to_g2_point` with the fixed signature DST. The work area needs at least 8184 bytes plus the message length. The inputs stay shared. The work area, output and working stack are exclusive.
- The [bounds](../../lean/verification-scope.json) cover all five calls. Stack use reaches 3968 bytes on ARM64, 4080 on RISC-V and 3776 on x86-64 including its incoming return slot. The loader supplies the bound code, literals and features. The proof covers ARM64 FPCR preservation and the RISC-V scalar Sail board with two bytes of executable fetch padding.

## Function `crypto_bls_fast_verify`

Runs `fastAggregateVerify`, without the check of `crypto_bls_fast_aggregate_verify`.

### Signature

```
crypto_bls_fast_verify(public_keys, message, signature, work, valid) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `public_keys` | input | `BlsPublicKeyList` |
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `signature` | input | `BlsSignature` |
| `work` | scratch | The `work` part of a `BlsScratch` |
| `valid` | output | [`Valid`](secp256k1.md#type-valid) |

### Caller must

- Pass a valid `BlsPublicKeyList` and a valid `ByteList` in `message`. They are not checked.
- Pass `work` of at least `CRYPTO_BLS_SCRATCH` - 8 + `count` of `message` bytes.
- Keep `work` and `valid` apart from each other and from the inputs.

### Function does

- Writes 0 first.
- Stops when the list is empty or a key fails its check (`crypto_bls_aggregate_keys`).
- Holds the 144-byte sum and its 48-byte compressed encoding on the stack, and runs `crypto_bls_core_verify` with it. A sum at the point at infinity fails there.

### Function never

- Reads more than the keys, `signature`, the `ByteList` header and its `count` bytes.
- Writes more than `work`, `valid` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 256 bytes on x86-64 (return address included), 288 bytes on ARM64, 304 bytes on RISC-V.
- Stack including callees: 4032 bytes on x86-64 (return address included), 4256 bytes on ARM64, 4384 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `crypto_bls_fast_verify`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `public_keys`, `message`, `signature`, `work`, `valid`.

### Reference

[EthLib `fastAggregateVerify`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Bls/Signatures.lean) defines the verdict. The [adapter](../../lean/Reference/BlsFastVerify.lean) uses the list in its original order.

### Proofs

- The [ARM64](../../lean/Proofs/BlsFastVerify/ARMEqual.lean), [x86-64](../../lean/Proofs/BlsFastVerify/X86Equal.lean) and [RISC-V](../../lean/Proofs/BlsFastVerify/RISCVEqual.lean) proofs check the internal call, including the zero verdict on aggregation failure. A successful sum passes through G1 compression and the core verifier.
- The [expected statements](../../tests/runner/lean/ExpectedBlsFastVerifyStandard.lean) check the verdict, memory frame, stack, ABI and [step bounds](../../lean/verification-scope.json). The bounds use the list count and the SHA-256 work for the message.
- Keys, message and signature are public for the trace comparison. The caller must respect the shared inputs and exclusive work, output and stack throughout execution. The loader must supply the linked code, constants, permissions and target features. RISC-V uses the scalar Sail board with two executable bytes after the compressed return.

## Type `BlsSecretKey`

A secret key SK of the draft section 2.3.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `sk` | 32 bytes | SK, a big-endian number |

### Rules

- 32 bytes.
- A valid key is from 1 to r - 1, with r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001.

## Type `BlsPublicKey`

A point of G1 in the compressed form of [bls12-381.md](bls12-381.md#type-g1compressed).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `point` | 48 bytes | The compressed point |

### Rules

- 48 bytes.

## Type `BlsSignature`

A point of G2 in the compressed form of [bls12-381.md](bls12-381.md#type-g2compressed).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `point` | 96 bytes | The compressed point |

### Rules

- 96 bytes.

## Type `BlsPublicKeyList`

A list of public keys.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Where the keys start, from the buffer start |
| 16 | `count` | u64 | Number of keys |

### Rules

- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- The keys follow each other from `offset`, 48 bytes each.
- `offset` + 48 * `count` is at most `size`.

## Type `BlsSignatureList`

A list of signatures.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Where the signatures start, from the buffer start |
| 16 | `count` | u64 | Number of signatures |

### Rules

- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- The signatures follow each other from `offset`, 96 bytes each.
- `offset` + 96 * `count` is at most `size`.

## Type `BlsIndexList`

A list of key indices.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Where the indices start, from the buffer start |
| 16 | `count` | u64 | Number of indices |

### Rules

- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- The indices follow each other from `offset`, a u64 each.
- `offset` + 8 * `count` is at most `size`.

## Type `BlsKeyCache`

The checked keys of each index.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `key_stride` | u64 | Bytes from one key to the next at `keys` |
| 16 | `offset` | u64 | Where the entries start, from the buffer start |
| 24 | `count` | u64 | Number of entries |

### Rules

- The buffer starts at a multiple of 8.
- `key_stride` is a multiple of 8.
- `offset` is at least 32 and a multiple of 8.
- Entry i is the `BlsKeyEntry` at `offset` + 152 * i.
- `offset` + 152 * `count` is at most `size`.

## Type `BlsKeyEntry`

The check of one key.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `status` | u64 | 0 empty; 1 the key passes `crypto_bls_key_validate`; 2 it fails |
| 8 | `key` | `BlsPublicKey` | The key of the entry |
| 56 | `point` | [`G1Xy`](bls12-381.md#type-g1xy) | With status 1: the point of the key |

### Rules

- 152 bytes.

## Type `BlsScratch`

The workspace of the hash to G2 and of the pairing.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `work` | bytes | Written and read by the function |

### Rules

- The buffer starts at a multiple of 8.
- `size` gives the accessible extent, including the eight-byte header. A size of `CRYPTO_BLS_SCRATCH` plus the message count suffices. Functions with a documented short-buffer return accept smaller extents down to the header.

## Constant `CRYPTO_BLS_SCRATCH`

The fixed part of the `size` of a `BlsScratch`.

## Constant `CRYPTO_INVALID_SIGNATURE`

A signature does not decompress to a point of the curve.

## Constant `CRYPTO_EMPTY_LIST`

A list that needs at least one entry has none.

## Test vectors

- cryptography-specs v0.3.0, `tests/cryptography/bls`: the handlers `sign`, `verify`, `aggregate` and `fast_aggregate_verify`, from [bls12-381-tests v0.1.2](https://github.com/ethereum/bls12-381-tests/tree/89ff3a86f1a9b89a555495f7535c853cda589320), and `eth_aggregate_pubkeys` and `eth_fast_aggregate_verify`, from [consensus-specs v1.7.0-beta.4](https://github.com/ethereum/consensus-specs/tree/aa16bb4c156184e9548a997d53efaf2a228a6304)
  - File: `tests/cryptography/bls/SHA256SUMS` at commit `bb6dfe55198243682bc2eaf94611af2dbce1be6f`, SHA-256 `beab1a4d6a7a32ab411850846500f20d592cacdbf541425efcfa311ac116d3cf`, which pins each case file.
  - A case whose output is null must give the status of its failure: `CRYPTO_INVALID_PRIVATE_KEY`, `CRYPTO_EMPTY_LIST`, `CRYPTO_INVALID_SIGNATURE` or `CRYPTO_INVALID_PUBLIC_KEY`.
- Generated cases
  - Secret keys 1, 2, 3, r - 1, r - 2, (r - 1) / 2, (r + 1) / 2, 2^128, 2^254 + 1 and 20 random keys; 0, r, r + 1 and 2^256 - 1 as bad keys.
  - Signatures of messages of 0, 1, 31, 32, 33, 55, 56, 63, 64, 65, 100, 128, 200, 255, 256 and 1000 bytes, each checked as is, against another message, against another key and with a flipped bit.
  - Public keys and signatures at infinity, off the subgroup, and with the bad encodings of [bls12-381.md](bls12-381.md#test-vectors).
  - Aggregates of 1, 2, 3, 5 and 12 signatures of one message, checked with their keys and with a missing key; an empty list; lists with the point at infinity, a point off the subgroup and bad encodings.
  - Keys that cancel: a key and its negation, whose sum is the point at infinity.
  - A key twice in one list, checked against the signature of the key twice and of the key once.
- `crypto_bls_fast_aggregate_verify_cached`: every case above of `verify`, `fast_aggregate_verify` and `eth_fast_aggregate_verify` with at least one key, with the keys at a stride of 48 and the indices 0 to n - 1. Each runs with an empty cache, again with the cache it filled, and with a cache filled by the case before. The expected result is that of the case.
- `crypto_bls_key_cache_fill`: the same cases: entries 0 to n - 1 of a new cache of count n filled in two calls split at n / 2, the second asking past the count, then a call past the count. Each entry must hold status 1 when `crypto_bls_key_validate` gives 1 for its key, else 2, and the key; a second fill changes no byte, and one over an entry of another key writes this key back. Then `crypto_bls_fast_aggregate_verify_cached` on that cache must give the case's result and leave each entry of status 1 as it was. Also each `key_validate` case: a cache of one entry must get status 1 when the case gives 1, else 2.
- Built from those cases: the keys at a stride of 128 in another order, an index twice, and an index at `count` of the cache.
  - Expected results: `py_arkworks_bls12381` 0.5.0 for the points, the hash to G2, the subgroup checks and the pairing check, with the steps of `Signatures.lean` written out in [tests/generator/bls.py](../../tests/generator/bls.py).

## Results

<!-- CI generates the tick table for each function here. -->

### `crypto_bls_sk_to_pk`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `crypto_bls_sign`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_verify`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_aggregate`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_fast_aggregate_verify`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_key_validate`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_eth_aggregate_pubkeys`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_eth_fast_aggregate_verify`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_fast_aggregate_verify_cached`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_key_cache_fill`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_secret_key`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_key_validate_point`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_aggregate_keys`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_core_verify`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_core_verify_point`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `crypto_bls_fast_verify`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
