import Proofs.Ed25519PublicKey.ARM64MulRoundResources
import Proofs.Ed25519PublicKey.ARM64MulFootprint
import Proofs.Ed25519PublicKey.ARM64MulDestination
import Proofs.Ed25519PublicKey.ARM64MulOutputGrants

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.Reference.SHA512Block (Word)

theorem inStack (sp : Word) (down off : Nat)
    (split : 1504 = down + off) : sp - BitVec.ofNat 64 down = sp - 1504#64 + BitVec.ofNat 64 off := by
  have sum : (1504#64 : Word) = BitVec.ofNat 64 down + BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add, ← split]
  rw [sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem outputSeparation (src dst : Nat) (lower : src < dst) (bounded : dst ≤ 1504) :
    32 ≤ (BitVec.ofNat 64 src - BitVec.ofNat 64 dst).toNat := by
  have ft : src < 2^64 := by omega
  have tt : dst < 2^64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ft, Nat.mod_eq_of_lt tt, Nat.mod_eq_of_lt (by omega)]
  omega

attribute [local irreducible] publicKeyMultiplyEntry mulOutput mulFinished mulPrefix mulEntered

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_mulReturnMath {windows base s}
    (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (frame : SnapshotFrameGrant (publicKeyMultiplyEntry windows s))
    (baseCopy : SnapshotSequenceGrant (mulPointers (publicKeyMultiplyEntry windows s)) .x2 256)
    (neutral : MulNeutralGrant (publicKeyMultiplyEntry windows s))
    (resources : ∀ n < 256, MulRoundResources (mulPrefix (publicKeyMultiplyEntry windows s) n)) :
    MulReturnMath (publicKeyMultiplyEntry windows s) := by
  let entry := publicKeyMultiplyEntry windows s
  let finished := mulFinished entry
  have available : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have grants i := publicKey_savedSlot_grants windows s available read stable write i
  have entrySP := mulEntry_stack path aligned frameAligned (fun i => (grants i).2)
  have start := (mulEntered_geometry entry frame baseCopy neutral).1
  have serial := publicKey_replays windows base s path
  have before : PointStackGrants s.sp s := by
    intro n fits
    have bound := publicKey_stackGrants windows s available read stable write n 8 fits
    cases windows <;> exact bound
  have ready : PointStackGrants s.sp finished := by
    unfold finished mulFinished
    exact before.transport (serial.linkedMulEntry.trans (serial.multiply.linkedPrefix 256 (by decide)))
  have stack : finished.sp = s.sp - 768#64 := by
    unfold finished mulFinished
    have prefixStack := (mulPrefix_keepsAbove path.mul resources 256 (by decide) 256 (by decide) (by decide)).1
    have e : entry.sp = s.sp - 288#64 := entrySP
    rw [start, e, BitVec.sub_sub] at prefixStack
    exact prefixStack
  have x19 : finished.readReg64 .x19 = entry.readReg64 .x0 := by
    unfold finished mulFinished
    exact mulPrefix_destination path.mul resources frame baseCopy neutral 256 (by decide)
  have destination : entry.readReg64 .x0 = s.sp - 224#64 := by
    have a := publicKeyMultiply_arguments windows s
    have beforeSP := a.2.2.2.2.1.symm.trans entrySP
    rw [show entry.readReg64 .x0 = _ from a.1, beforeSP,
      show 288#64 = 224#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have rPtr := stack.trans (inStack s.sp 768 736 (by decide))
  have wPtr := x19.trans (destination.trans (inStack s.sp 224 1280 (by decide)))
  have readWords (i j : Fin 4) : finished.mem.canRead
      (finished.sp + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
    rw [rPtr]
    have allow := (ready (736 + 32 * i.val + 8 * j.val) (by have := i.isLt; have := j.isLt; omega)).1
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at allow
    exact allow
  have writeWords (i j : Fin 4) : finished.mem.canWrite (mulDest finished i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
    rw [mulDest, wPtr]
    have allow := (ready (1280 + 32 * i.val + 8 * j.val) (by have := i.isLt; have := j.isLt; omega)).2
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at allow
    exact allow
  have apart (i : Fin 4) (j : Fin 128) : 32 ≤
      (finished.sp + BitVec.ofNat 64 j.val - mulDest finished i.val).toNat := by
    rw [mulDest, rPtr, wPtr, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add, shifted_delta]
    exact outputSeparation _ _ (by have := j.isLt; omega) (by have := i.isLt; omega)
  have copy := mulCopy_fromGrants finished readWords writeWords apart
  have savePtr : (mulOutput entry).sp + 384#64 = entry.sp - 96#64 := by
    unfold mulOutput
    rw [mulOutput_shape]
    have copied := mulCopy_stack finished copy 4 (by decide)
    rw [show (mulCopyPrefix (mulFinished entry) 4).sp = finished.sp from copied, stack,
      show entry.sp = s.sp - 288#64 from entrySP, BitVec.sub_sub,
      show 768#64 = 384#64 + 384#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    rfl
  refine ⟨copy, x19, ?_, ?_⟩
  · rw [savePtr, frame.frameAligned]
    rfl
  · intro i
    rw [savePtr]
    unfold mulOutput
    apply mulOutputCopy_readable
    have saved : entry.sp - 96#64 = s.sp - 1504#64 + BitVec.ofNat 64 1120 := by
      rw [show entry.sp = s.sp - 288#64 from entrySP, BitVec.sub_sub]
      exact inStack s.sp 384 1120 (by decide)
    rw [saved]
    have grant := (ready (1120 + 8 * i.val) (by have := i.isLt; omega)).1
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at grant
    exact grant

end Crypto.Ed25519.PublicKey.ARM64
