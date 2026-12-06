import Proofs.Ed25519PublicKey.RISCV64SHAFramePreservation

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey (CallerGeometry literalRegion)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private abbrev updateImage := Crypto.SHA512SeedImage.RISCV64.update
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final

set_option maxRecDepth 8192 in
theorem seedWrapper_finalEnteredPhase {scope : BorrowScope} {s : CPU}
    (init : SeedWrapperInitialization s)
    (callUpdate : SegmentAccess seedWrapperUpdateImage seedWrapperUpdate (seedWrapperInitReturn s) (seedWrapperUpdateEntry s))
    (update : SeedUpdateCallPlacement (seedWrapperUpdateEntry s))
    (final : CallerFinalDispatch s) :
    ScopedSeedPhase scope s (seedFinalizeEntered (seedWrapperFinalEntry s)) := by
  have save : ScopedSeedPhase scope s (seedWrapperEntered s) :=
    ScopedSeedPhase.segment init.save (by decide +kernel) (by decide +kernel) seedWrapperSave_decode
  have args : ScopedSeedPhase scope (seedWrapperEntered s) (seedWrapperInitEntry s) :=
    ScopedSeedPhase.segment init.args (by decide +kernel) (by decide +kernel) seedWrapperInitArgs_decode
  have iv : ScopedSeedPhase scope (seedWrapperInitEntry s) (seedWrapperInitReturn s) :=
    seedInitCall_borrowed _ init.leaf
  have prepare : ScopedSeedPhase scope (seedWrapperInitReturn s) (seedWrapperUpdateEntry s) :=
    ScopedSeedPhase.segment callUpdate (by decide +kernel) (by decide +kernel) seedWrapperUpdateArgs_decode
  have copied : ScopedSeedPhase scope (seedWrapperUpdateEntry s) (seedWrapperUpdateReturn s) :=
    seedUpdateCall_borrowed _ update
  have finalArgs : ScopedSeedPhase scope (seedWrapperUpdateReturn s) (seedWrapperFinalEntry s) :=
    ScopedSeedPhase.segment final.args (by decide +kernel) (by decide +kernel) seedWrapperFinalArgs_decode
  have finalSave : ScopedSeedPhase scope (seedWrapperFinalEntry s) (seedFinalizeEntered (seedWrapperFinalEntry s)) :=
    ScopedSeedPhase.segment final.save (by decide +kernel) (by decide +kernel) seedFinalizeFrame_decode
  exact save.trans (args.trans (iv.trans (prepare.trans (copied.trans (finalArgs.trans finalSave)))))

end Crypto.Ed25519.PublicKey.RISCV64
