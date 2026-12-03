# ARM64 owned view model

How the memory the caller owns relates to the hardware during an ARM64 call.

## Source

- Model: [ARM64OwnedView.lean](../../lean/Models/ARM64OwnedView.lean).
- Used by: the ARM64 `crypto_sha256` `equal` proof.

## Assumptions

- Owned accesses read live, permitted and truthful bytes (`OwnedViewRel`): caller and target memory profile.
- Accesses of different kinds to the same owned address agree (`OwnedKindCoherent`): caller and target memory profile.
- A writable owned byte has no other owned alias (`WritableAliasSafe`, `AliasSeparated`): caller.
- Each hardware outcome matches the imported update and its byte events (`InstructionConformance`): trusted target profile.
- A finished environment action restores the thread's CPU context (`EnvironmentConformance`): trusted scheduler and runtime.
- The loaded symbol and bytes are the recorded image (`LoadedProgramBinding`): loader and deployment.
