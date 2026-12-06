import Proofs.Ed25519PublicKey.ARM64BoundOperands
import Proofs.Ed25519PublicKey.ARM64CallerSeedHash

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.Ed25519.PublicKey (CallerGeometry basePoint linkedTwiceCoefficient reference)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.SHA512Block.ARM64 (SeedFrameRestored SeedWrapperSource)

set_option maxRecDepth 8192 in
theorem publicKey_scheduledResultFromCaller {windows base s} {seed : Vector UInt8 32}
    (path : PublicKeyPlacement windows base s)
    (loadedSeed : CallerSeedLoaded s seed) (loadedIV : InitHashLoaded windows base s)
    (readSeed : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readBase : ∀ (i k : Fin 4), s.mem.canRead
      (base + 6112#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true)
    (loadedBase : BasePointLoaded s (base + 6112#64))
    (loadedCoefficient : fieldAt s (base + 5880#64) = linkedTwiceCoefficient)
    (keptAfterExpand : ∀ (i : Fin 12) (j : Fin 8),
      let addr := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      (publicKeyExpanded windows s).mem.cells addr = (publicKeySaved s).mem.cells addr)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (env : BorrowEnvironment (publicKeyScope windows base s) (fun _ => True)) :
    ∃ events out, LinkedReplay s events (publicKeyReturned windows base s) ∧
      LinkedSchedule env 0 s events out ∧
      fieldAt out (s.readReg64 .x1) = reference seed ∧ PublicKeyABI s out ∧
      ∀ e ∈ events, CallAccess (publicKeyScope windows base s) (observedAccessEvent e) := by
  have available : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64 :=
    subAligned s.sp 96 (by omega) (by decide) (beq_iff_eq.mp aligned)
  have source := publicKey_seedHash_fromCaller path geometry aligned frameAligned read stable write readSeed scope
    loadedSeed loadedIV
  exact publicKey_scheduledResultFromOperands path source readBase loadedBase loadedCoefficient keptAfterExpand
    geometry aligned read stable write scope env

end Crypto.Ed25519.PublicKey.ARM64
