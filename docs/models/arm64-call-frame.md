# ARM64 call frame model

How the FPCR register is carried across the imported ARM64 steps.

## Source

- Model: [ARM64CallFrame.lean](../../lean/Models/ARM64CallFrame.lean).
- Used by: the ARM64 `crypto_sha256` `equal` proof.

## Assumptions

- Each step is the imported fetch and evaluate step for one of the 151 decoded SHA-256 instruction words: defined in the model.
- Only ordinary scalar instructions are admitted, with no FP, SIMD, system register, syscall, call or atomic forms: defined in the model.
- Every admitted instruction leaves the physical FPCR unchanged (`HardwareFPCRFrames`): trusted target profile.
