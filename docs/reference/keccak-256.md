# Keccak-256

Hash.

## Contents

### Functions

- [`crypto_keccak256`](#function-crypto_keccak256): hashes a byte string with Keccak-256.

### Types

- [`KeccakDigest`](#type-keccakdigest): a Keccak-256 result.

## Spec

- Document: [FIPS 202](https://doi.org/10.6028/NIST.FIPS.202), August 2015.
- Section: 5.2, `KECCAK[c]` with c = 512 and d = 256, on the message itself.
- Keccak-256 is the hash that Ethereum calls `keccak256`. It is not SHA3-256, which hashes the message with 2 more bits.

## Reference

The Lean reference applies EthLib's `keccak256` to the payload of the `ByteList`. [Lean reference](../../lean/Reference/Keccak256.lean), [pinned EthLib implementation](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Hash/Keccak.lean).

## Function `crypto_keccak256`

Hashes the bytes in a `ByteList` with Keccak-256 and writes the result to a `KeccakDigest`.

### Signature

```
crypto_keccak256(message, digest) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `message` | input | [`ByteList`](sha-256.md#type-bytelist) |
| `digest` | output | `KeccakDigest` |

### Returns

- `CRYPTO_OK`, always.

### Caller must

- Supply a readable, 8-byte-aligned `ByteList` and establish its accessible extent independently of the header. Its declared `size` fits in that extent. The aligned `offset` is at least 24, and `offset + count` fits in `size`.
- Supply a disjoint writable, 8-byte-aligned 32-byte `digest`. Supply the readable and writable private stack space below, with the ABI stack alignment and a valid return address. Keep the private stack and digest apart from the mapped image.
- Keep the input and image shared and stable while the call runs. Give the call exclusive use of the digest and its private stack. Protect secret-dependent setup, invocation timing, use of the digest, and reuse of private stack bytes.

### Function does

- Returns zero and writes all 32 bytes independently of the previous digest or private stack contents.
- Absorbs the `count` bytes that start at `offset` in blocks of 136 bytes, with Keccak-f[1600] after each block.
- Pads the last block with pad10*1: the byte 0x01 after the message, zeros, and 0x80 in the last byte of the block.
- Writes the first 32 bytes of the state to `digest`.

### Function never

- Reads more than the `ByteList` header and its `count` bytes.
- Writes more than `digest` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.
- Branches or picks an address based on message bytes.

### Limits

- Stack: 496 bytes on x86-64 (return address included), 400 bytes on ARM64, 432 bytes on RISC-V.
- Permutations: `floor(count / 136) + 1`.
- Modeled instruction bound on ARM64 is `8208 + 7351 * floor(count / 136)`. The x86-64 bound is the length of its decoded call path for the public count. The RV64 bound counts up to two architectural observations per instruction on its decoded path for the public count. These paths include initialization, full blocks, padding, digest storage, and return.
- No extra workspace, resource handles, or OS services.

### ABI

- Role: L2.
- Symbol: `crypto_keccak256` (`_crypto_keccak256` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `message`, `digest`.
- ARM64 preserves x18, x19–x30, SP, the full vector register file, FPSR, FPCR, and TPIDR_EL0.
- RV64 preserves GP, TP, and the modeled Sail system registers.

## Type `KeccakDigest`

A Keccak-256 result.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `z` | 32 bytes | The first 32 bytes of the state, lanes 0 to 3, each lane little endian |

### Rules

- 32 bytes.
- The buffer starts at a multiple of 8.

## Test vectors

- Generated messages
  - Every length from 0 to 599 bytes, and 1087, 1088, 1089, 4096, 65536 and 100000 bytes; all zeros and all 0xff at 0, 135, 136 and 137 bytes.
  - Expected results: `Keccak(1088, 512, message, 0x01, 32)` of the Keccak team's `CompactFIPS202.py` at [XKCP@d20c8fc](https://github.com/XKCP/XKCP/blob/d20c8fcaecc543f816a0721d0dfc13b4cf27c14d/Standalone/CompactFIPS202/Python/CompactFIPS202.py), SHA-256 `0b731097a4dfcf33fdaf395ac0bee81c6a6ebff2975590c35ad8cd8d6f3c204f`.
- devp2p ENR example
  - File: [`enr.md`](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/enr.md), SHA-256 `29260bceb96e289140dc08c1336e1f26e070613664a7ec6db72fffbfb85cc58d`.
  - The node ID, the hash of the 64-byte public key, and the hash of the record content that the signature covers.

## Proofs

The `equal` claims apply the shared stateless baseline to the common-ABI entry and pinned EthLib reference. All three roots start from the original caller CPU and permissions. The ARM64 and RV64 proofs use a separate restricted permission view to establish the data-access footprint and transfer it to the original execution by equality of public traces. The ARM64 instruction schedule carries every incoming FPCR bit pattern through the call, including the executions used for timing. The RV64 root also retires the same instructions in pinned Sail and preserves GP, TP, the modeled system registers, and the two image bytes after the last compressed return that Sail fetches. [Stateless baseline](../../lean/Proofs/StatelessBaseline.lean) · [Typed expected statements](../../tests/runner/lean/ExpectedKeccak256.lean) · [RISC-V model and caller assumptions](../models/riscv64.md)

| ISA | Theorem | Linked profiles |
|---|---|---|
| ARM64 | [`Crypto.Keccak256.ARM64.keccak256.equal`](../../lean/Proofs/Keccak256/ARM64Equal.lean) | Linux, Windows, macOS, baseline and accelerated |
| x86-64 | [`Crypto.Keccak256.X86_64.keccak256.equal`](../../lean/Proofs/Keccak256/X86Equal.lean) | Linux, Windows, macOS, baseline and accelerated |
| RISC-V | [`Crypto.Keccak256.RISCV64.keccak256.equal`](../../lean/Proofs/Keccak256/RISCV64Equal.lean) | Linux RV64GC |

Argument addresses, offset, count, the stack and return addresses, and the code mapping are public. The payload is secret. The contract permits publication of the digest and zero status. The architectural timing model uses instruction costs determined by the public observations.

Verification depends on hardware conforming to the modeled scalar instructions, including ARM64 FPCR preservation, the runtime loader mapping the exact recorded code and constant table, the documented caller permissions and ABI, and a scheduler that preserves the borrowed regions and resumes the invocation’s CPU context. CI checks the linked image for all 13 profiles, audits the trusted axioms, replays the proof in a fresh kernel, and matches the externally pinned expected statement and semantic dependencies. [Verification scope](../../lean/verification-scope.json)

## Results

<!-- CI generates the tick table for each function here. -->

### `crypto_keccak256`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
