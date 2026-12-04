# RISC-V Sail scalar model

How Sail executes the library’s scalar RV64 instructions.

## Source

- Model: [LeanRV64D at `4eacee5` (regenerated with Sail 0.20.3 from the same sail-riscv b7d13572, no hand edits)](https://raw.githubusercontent.com/opencompl/sail-riscv-lean/4eacee5d3dc791a4bf4a20696ee5a147db922409/LeanRV64D.lean).
- Used by: the 17 Linux RV64 claims in [SHA-256](../reference/sha-256.md), [HMAC](../reference/hmac.md), [HKDF](../reference/hkdf.md), [Keccak-256](../reference/keccak-256.md), [ChaCha20](../reference/chacha20.md), [Poly1305](../reference/poly1305.md), [ChaCha20-Poly1305](../reference/chacha20-poly1305.md) and [CTR](../reference/ctr.md). [Claim registry](../../lean/verification-scope.json).

## Assumptions

- ISA semantics and hardware correspondence: Trusted at the pinned Sail revision for the supported scalar instructions.
- Lean runtime: The repository and upstream manifests pin the same [Sail runtime at `e4745c8` (v10)](https://raw.githubusercontent.com/rems-project/lean-sail/e4745c82fe329f162700020dcd31da6b342473b9/lakefile.toml). The local proof toolchain is [Lean 4.36.0](../../lean-toolchain).
- Platform services: The [local platform module](../../lean/Models/SailPlatform/LeanRV64D/RiscvExtras.lean) supplies seven external definitions. Terminal I/O and reservation creation or cancellation return an error. Reservation checks and experimental-extension enablement return false.
- Source integrity: The [dependency checker](../../tests/runner/check_lean_dependencies.py) checks the Git pin and unchanged upstream checkout. It compares the local platform module byte for byte with the pinned source plus the seven [platform bindings](../../tests/runner/prepare_riscv64_sail_profile.py).
- Caller state: The caller supplies the LP64D entry state and mapped bytes. The [Sail board profile](../../lean/Models/RISCV64SailBoard.lean) requires machine mode, compressed instructions, bare address translation and disabled PMP. Correspondence between this physical-memory profile and a deployed Linux process is trusted.
- Memory placement: The loader places the linked image, stack and borrowed data in ordinary RAM at addresses `0x80000000` through `0xffffffff`. The caller supplies the load, store and execute permissions used by the [Sail memory proofs](../../lean/Models/RISCV64SailMemoryPlatform.lean).
- Fetch padding: An aligned fetch can read four bytes at a compressed instruction. The [SHA-256 placement proof](../../lean/Proofs/RISCV64/SailPlacement.lean) checks the two-byte return at offset `0x414` and requires executable bytes through offset `0x417`.
- Memory interleaving: The [memory schedule](../../lean/Proofs/RISCV64/Scheduling.lean) preserves borrowed cells between instructions. [Code preservation](../../lean/Proofs/RISCV64/SailBorrowPlacement.lean) also requires the environment to preserve execute permission over fetch padding.
- Instruction semantics: [`stepScalar`](../../lean/Models/RISCV64Sail.lean) uses Sail fetch, decode, compressed expansion, execution and PC update. The [dispatcher proof](../../lean/Models/RISCV64SailHart.lean) compares every supported scalar case with the pinned Sail dispatcher.
- Retirement: [`active_of_retirement`](../../lean/Models/RISCV64SailHartRun.lean) connects successful scalar retirement and PC commitment to Sail's active-hart step under its uninterrupted-hart premise.
- Linked bytes: The [generated decode certificates](../../lean/Proofs/RISCV64/Generated) check linked instruction starts. The [HMAC](../../lean/Proofs/HMACSHA256/RISCV64SailAcceptedOffsets.lean) and [HKDF](../../lean/Proofs/HKDFSHA256/RISCV64SailAcceptedOffsets.lean) certificates cover additional halfword offsets admitted by their decoders. Loader correspondence to the checked image is a caller premise.
- Symbolic execution: The proofs use a local symbolic state for their loop and memory arguments. The [state agreement relation](../../lean/Models/RISCV64SailStep.lean#L8) connects its registers, program counter and memory to the Sail machine.
- Scheduled execution: The [Sail schedule](../../lean/Proofs/RISCV64/SailOpSchedule.lean) ties each architectural observation to the decoded instruction on the resumed machine. The [claim audit](../../lean/Proofs/SailClaimAudit.lean) checks for Sail execution conclusions in the registered safety and timing claims.
- Timing: The claims use the specified observation-dependent cost function. Relating it to physical cycles and microarchitectural effects requires a separate model.
- Validation: The [RV64 supporting-proof runner](../../tests/runner/check_riscv64_supporting_proofs.sh) builds the proofs, audits their axioms, replays the kernel and compares the built SHA-256 image with the Lean image. The [decode generator](../../tests/runner/generate_riscv64_sail_decode.py) supports `--check` to compare its output with the checked-in certificates.
