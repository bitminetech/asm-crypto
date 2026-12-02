# ARM64 platform profile

What the OS and caller must provide to an ARM64 leaf call under AAPCS64.

## Source

- Model: [ARM64PlatformProfile.lean](../../lean/Models/ARM64PlatformProfile.lean), pinned to [AAPCS64 2026Q3@a1b5345](https://github.com/ARM-software/abi-aa/blob/a1b53459479e88f3492ca9b11a161313764ab138/aapcs64/aapcs64.rst).
- Used by: the ARM64 `crypto_sha256` `equal` proof.

## Assumptions

- FPCR.NEP is clear on entry (`NEPClear`): caller.
- Entry uses the ordinary non streaming SME interface (`OrdinaryScalarEntry`): caller.
- Admitted instructions keep the omitted SME state (`HardwareSMEFrames`): trusted target profile.
- Finished environment actions restore the omitted ABI state (`EnvironmentOpaqueABIRestores`): trusted runtime.
- Every real environment read, write, release and protection change is reported (`EnvironmentEventSoundness`): trusted environment.
- The caller's X29 frame chain is valid and protected (`callerFrameChainValid`): caller.
- The leaf may skip its own X29 frame record (`leafFrameException`): platform ABI.
- Caller ABI memory, TLS and SME save areas stay protected (`callerABIMemoryProtected`): caller and runtime.
- The stack is committed and probed, with separate handler headroom (`preparedStack`): platform adapter.
- Unwind registration covers this exact function (`unwindBinding`): loader and deployment.
- Armv8.0-A baseline instructions are available (`executionFeatures`): deployment prerequisites.
- Owned buffers are ordinary byte memory with no device effects (`ordinaryByteAddressableMemory`): caller and target memory profile.
- Ownership handoff between threads uses the target's synchronization (`synchronizedOwnershipHandoff`): caller.
- The normal return through LR is valid (`normalReturnContext`): caller and platform.
- No exception, longjmp or cancellation escapes through the call (`noEscapingControlTransfer`): runtime policy.
