import Proofs.Ed25519PublicKey.ARM64MulResultGeometry
import Proofs.Ed25519PublicKey.ARM64PointResources
import Proofs.Ed25519PublicKey.ARM64PowerSeed
import Proofs.Ed25519PublicKey.ARM64EncoderPowerInputs

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside)
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals)
open Crypto.Reference.SHA512Block (Word)

theorem powerSaved_arguments (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    let ready := powerSaved s
    ready.readReg64 .x0 = s.readReg64 .x0 ∧ ready.sp = s.sp - 160#64 ∧
      ready.mem = frameMem s 96#64 := by
  unfold powerSaved powerSave
  rw [enter_caller s 64#12 frame.aligned frame.frameAligned frame.write]
  constructor
  · simp (config := {decide := true}) [enteredState, reserveLocals, Arm64.State.readReg64,
      Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write]
  · refine ⟨?_, rfl⟩
    change s.sp - 96#64 - 64#64 = _
    rw [BitVec.sub_sub]
    rfl

private theorem savedPowerGrants {root : Word} {s : Arm64.State} (grants : PointStackGrants root s) :
    PointStackGrants root (powerSaved s) := by
  intro off fits
  have first : powerSave.all linkedInstruction = true := by decide +kernel
  exact ⟨decoded_keepsReadable _ _ _ _ first (grants off fits).1, decoded_keepsWritable _ _ _ _ first (grants off fits).2⟩

attribute [local irreducible] powerSaved powerEntered

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerSeed_fromCallerStack {root : Word} {s : Arm64.State}
    (frame : SnapshotFrameGrant s)
    (avail : 1504 ≤ root.toNat) (align : root &&& 15#64 = 0#64)
    (stack : s.sp = root - 480#64) (input : s.readReg64 .x0 = root - 160#64)
    (grants : PointStackGrants root s) :
    PowerSeedAccess (powerSaved s) ∧
      fieldAt (powerSaved s) ((powerSaved s).readReg64 .x0) = fieldAt s (s.readReg64 .x0) := by
  let saved := powerSaved s
  have view := powerSaved_arguments s frame
  have sp : saved.sp = root - 640#64 := by
    rw [show saved.sp = s.sp - 160#64 from view.2.1, stack, BitVec.sub_sub]
    rfl
  have savedGrants := savedPowerGrants grants
  have seed : PowerSeedAccess saved := by
    refine ⟨?_, ?_, ?_⟩
    · unfold Arm64.State.spAligned
      rw [sp]
      exact beq_iff_eq.mpr (subAligned root 640 (by omega) (by decide) align)
    · intro i
      simp only [powerSeedSource, if_true]
      rw [show saved.readReg64 .x0 = s.readReg64 .x0 from view.1, input, inStack root 160 1344 (by decide)]
      have allowed := (savedGrants (1344 + 8 * i.val) (by have := i.isLt; omega)).1
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at allowed
      exact allowed
    · intro i
      rw [sp, inStack root 640 864 (by decide)]
      have allowed := (savedGrants (864 + 8 * i.val) (by have := i.isLt; omega)).2
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at allowed
      exact allowed
  have source : fieldAt saved (saved.readReg64 .x0) = fieldAt s (s.readReg64 .x0) := by
    rw [show saved.readReg64 .x0 = s.readReg64 .x0 from view.1]
    apply fieldAt_agrees
    intro j
    rw [show saved.mem = frameMem s 96#64 from view.2.2]
    apply writeWords_outside
    rw [stack, input, BitVec.sub_sub, show 480#64 + 96#64 = 576#64 from rfl,
      inStack root 160 1344 (by decide), inStack root 576 928 (by decide), BitVec.add_assoc,
      ← BitVec.ofNat_add, shifted_delta, BitVec.toNat_sub]
    have small : (BitVec.ofNat 64 (1344 + j.val)).toNat = 1344 + j.val :=
      Nat.mod_eq_of_lt (by have := j.isLt; omega)
    rw [small]
    change 96 ≤ (2^64 - 928 + (1344 + j.val)) % 2^64
    rw [show (2^64 - 928 + (1344 + j.val)) = 2^64 + (416 + j.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  exact ⟨seed, source⟩

set_option maxRecDepth 8192 in
theorem powerMath_fromCallerStack {base root s} (path : PowerPlacement base s)
    (frame : SnapshotFrameGrant s)
    (avail : 1504 ≤ root.toNat) (align : root &&& 15#64 = 0#64)
    (stack : s.sp = root - 480#64) (input : s.readReg64 .x0 = root - 160#64)
    (grants : PointStackGrants root s) :
    PowerMathPlacement base s (fieldAt s (s.readReg64 .x0)) := by
  have seed := powerSeed_fromCallerStack frame avail align stack input grants
  have initialized := powerSetup_initial _ seed.1
  refine powerMath_fromInitial path ?_ ?_
  · unfold powerEntered
    exact initialized.1
  · unfold powerEntered
    exact initialized.2.trans seed.2

end Crypto.Ed25519.PublicKey.ARM64
