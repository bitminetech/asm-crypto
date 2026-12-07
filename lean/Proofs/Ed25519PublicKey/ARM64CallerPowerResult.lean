import Proofs.Ed25519PublicKey.ARM64LinkedPowerPath
import Proofs.Ed25519PublicKey.ARM64CallerPowerSeed
import Proofs.Ed25519PublicKey.ARM64PowerDestination

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)

attribute [local irreducible] powerFinished powerCopied powerPrefix powerEntered


structure PowerTailAccess (base : Word) (s : Arm64.State) : Prop where
  copy : PowerCopyAccess (powerFinished base s)
  aligned : (((powerCopied base s).sp + 64#64) &&& 15#64 == 0#64) = true
  readable : ∀ i : Fin 12, (powerCopied base s).mem.canRead
    ((powerCopied base s).sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 8192 in
theorem powerTail_fromStack {base root s}
    (avail : 1504 ≤ root.toNat) (align : root &&& 15#64 = 0#64)
    (finalSP : (powerFinished base s).sp = root - 640#64)
    (dst : (powerFinished base s).readReg64 .x19 = root - 480#64)
    (ready : PointStackGrants root (powerFinished base s)) : PowerTailAccess base s := by
  let finished := powerFinished base s
  have copy : PowerCopyAccess finished := by
    refine ⟨?_, ?_, ?_⟩
    · unfold Arm64.State.spAligned
      rw [finalSP]
      exact beq_iff_eq.mpr (subAligned root 640 (by omega) (by decide) align)
    · intro i
      rw [finalSP, inStack root 640 864 (by decide)]
      have allow := (ready (864 + 32 + 8 * i.val) (by have := i.isLt; omega)).1
      rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at allow
      exact allow
    · intro i
      rw [dst, inStack root 480 1024 (by decide)]
      have allow := (ready (1024 + 8 * i.val) (by have := i.isLt; omega)).2
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at allow
      exact allow
  have ptr : (powerCopied base s).sp + 64#64 = root - 576#64 := by
    have copied : (powerCopied base s).sp = finished.sp := by
      unfold powerCopied
      exact powerOutput_stack _
    rw [copied, finalSP, show 640#64 = 576#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have aligned : (((powerCopied base s).sp + 64#64) &&& 15#64 == 0#64) = true := by
    rw [ptr]
    exact beq_iff_eq.mpr (subAligned root 576 (by omega) (by decide) align)
  have reads (i : Fin 12) : (powerCopied base s).mem.canRead
      ((powerCopied base s).sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [ptr, inStack root 576 928 (by decide)]
    have allow := (ready (928 + 8 * i.val) (by have := i.isLt; omega)).1
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at allow
    unfold powerCopied
    exact decoded_keepsReadable powerOutput finished _ 8 (by decide +kernel) allow
  exact ⟨copy, aligned, reads⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerReturnMath_fromCallerStack {base root s} (path : PowerPlacement base s)
    (frame : SnapshotFrameGrant s)
    (avail : 1504 ≤ root.toNat) (align : root &&& 15#64 = 0#64)
    (stack : s.sp = root - 480#64)
    (inp : s.readReg64 .x0 = root - 160#64) (out : s.readReg64 .x2 = root - 480#64)
    (grants : PointStackGrants root s) : PowerReturnMath base s := by
  let finished := powerFinished base s
  have entrySP : (powerEntered s).sp = root - 640#64 := by
    rw [powerEntered_stack s frame, stack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have finalSP : finished.sp = root - 640#64 := by
    unfold finished powerFinished
    exact (powerPrefix_stack path 255 (by decide)).trans entrySP
  have destination : finished.readReg64 .x19 = s.readReg64 .x2 := by
    unfold finished powerFinished
    exact powerPrefix_destination path 255 (by decide)
  have ready : PointStackGrants root finished := by
    unfold finished powerFinished
    exact grants.transport ((power_replays base s path).linkedPrefix 255 (by decide))
  have tail := powerTail_fromStack avail align finalSP (destination.trans out) ready
  exact ⟨powerMath_fromCallerStack path frame avail align stack inp grants, tail.copy, destination, tail.aligned, tail.readable⟩

end Crypto.Ed25519.PublicKey.ARM64
