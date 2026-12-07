import Proofs.Ed25519PublicKey.ARM64MulRoundResources
import Proofs.Ed25519PublicKey.ARM64CallerPointStart

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_mulRoundResources {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (mulEntryFrame : SnapshotFrameGrant (publicKeyMultiplyEntry windows s))
    (baseCopy : SnapshotSequenceGrant (mulPointers (publicKeyMultiplyEntry windows s)) .x2 256)
    (neutralGrants : MulNeutralGrant (publicKeyMultiplyEntry windows s)) :
    ∀ n < 256, MulRoundResources (mulPrefix (publicKeyMultiplyEntry windows s) n) := by
  have available : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have grants i := publicKey_savedSlot_grants windows s available read stable write i
  have mulSP := mulEntry_stack path aligned frameAligned (fun i => (grants i).2)
  have before : PointStackGrants s.sp s := by
    intro n fits
    have bound := publicKey_stackGrants windows s available read stable write n 8 fits
    cases windows <;> exact bound
  have native := publicKey_replays windows base s path
  have start := (mulEntered_geometry (publicKeyMultiplyEntry windows s) mulEntryFrame baseCopy neutralGrants).1
  rw [mulSP, BitVec.sub_sub] at start
  exact mulPrefix_resources path.mul native.multiply available (beq_iff_eq.mp aligned) start
    (before.transport native.linkedMulEntry)


end Crypto.Ed25519.PublicKey.ARM64
