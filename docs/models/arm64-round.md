# ARM64 round model

One round of the SHA-256 code.

Model: [ARM64Round.lean](../../lean/Models/ARM64Round.lean).

- The model executes the compression round at offsets `0x124` through `0x198`.
- The fragment contains 30 instructions.
- The loop counter update and branch follow the fragment.
- The recorded program is [ARM64SHA256Image.lean](../../lean/Models/ARM64SHA256Image.lean).
- [check_arm64_artifacts.py](../../tests/runner/check_arm64_artifacts.py) compares that image with the objects and the executables linked from the Linux, Windows and macOS archives.
- The full text image is 896 bytes, including alignment and constants.
- Its SHA-256 is `8c341cfdb8ad9f28a3c84008c8993ba79f1059ac316539aee04885fcbb174744`.

## Claims

- [`round_computes`](../../lean/Proofs/ARM64/Round.lean) proves the fragment's working words have the FIPS-shaped round result.
- `round_observations` proves that the fragment preserves memory and SP, advances PC by 120 bytes and reads its two four-byte words.
- [Constants.lean](../../lean/Proofs/ARM64/Constants.lean) proves that the image's constants match the imported reference.
- The complete callable proof is [NativeEqual.lean](../../lean/Proofs/ARM64/NativeEqual.lean), using the pinned imported ISA.
- [verification-scope.json](../../lean/verification-scope.json) records the registered claims and target checks.

## Assumptions

- The local decoder and instruction meanings are trusted Armv8.0-A assumptions for this fragment model.
- The supported instructions are 32-bit ADD with LSL, logical shifted-register operations, EXTR and scaled-register LDR W with UXTX.
- Unsupported instruction encodings return failure in the model.
- Memory is a total map from 64-bit addresses to bytes.
- Address arithmetic wraps modulo 2^64.
- A full entry and safety proof must establish valid, separated, non-wrapping accessible regions for the accesses.
- The model does not implement paging, access faults or physical instruction timing.
- The extraction and archive comparison code is trusted.
- The consuming application establishes final linking and runtime loading.
- Correspondence between the imported Lean FIPS transcription and the English standard requires review.
