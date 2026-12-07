import Proofs.Ed25519PublicKey.ARM64PointMaskTrace
import Proofs.Ed25519PublicKey.ARM64PointLatchTrace
import Proofs.Ed25519PublicKey.ARM64LinkedPointPath

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

private theorem selectForms (n : Nat) : (selectLoopCode n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have each : mulSelectWord.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    simp [selectLoopCode, ih, each]

private theorem linkedOfLocal {code : List Arm64.Instr} (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

def mulTailEvents (base : Word) (s : Arm64.State) (i : Fin 256) : List InstructionObservation :=
  maskTrace (base + 236#64) (mulAdded s).sp (scalarAddress (mulAdded s)) ++
    selectLoopTrace (base + 264#64) (mulAdded s).sp 16 ++
      latchEvents (base + 304#64) (mulAdded s).sp i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulTail_linkedObserved {base s} (place : MulRoundPlacement base s) (i : Fin 256)
    (count : (mulAdded s).readReg64 .x21 = BitVec.ofNat 64 i.val) :
    LinkedReplay (mulAdded s) (mulTailEvents base s i) (mulRound s) := by
  let added := mulAdded s
  let masked := mulMasked s
  let selected := mulSelected s
  let pick := scalarSelected added
  have mask := mulMask_effect added place.scalar
  have storedPC : masked.pc = base + 264#64 := by
    rw [show masked.pc = _ from mask.pc, place.afterAddPC, BitVec.add_assoc]
    rfl
  have keptText : (pointMulProgram base).CodeLoaded masked.mem := mask.mem.symm ▸ place.afterAddText
  have active : masked.status = .Running := mask.status.trans place.add.returned
  have first := mulMask_replaysPublic base added place.afterAddPC place.afterAddText place.add.returned place.scalar
  have choice := selectLoop_replaysPublic base masked pick place.select storedPC keptText active 16 (by decide)
  have choose := selectPrefix_effect masked pick place.select 16 (by decide)
  have selectedCount : selected.readReg64 .x21 = BitVec.ofNat 64 i.val := choose.index.trans (mask.index.trans count)
  have latchCode := pointMul_decodes.2.2.2.2.2.2.2.2.2.2.2.1
  have text := choice.keeps_code (selectForms 16) keptText
  obtain ⟨actual, latch⟩ := fragment_replay latchCode place.latchPC text place.latchLive
  have latchObs := (observations_exact latch).trans (mulLatch_observes selected i selectedCount)
  have latchStack : selected.sp = added.sp := choose.stack.trans mask.stack
  have branch : LinkedReplay selected (latchEvents (base + 304#64) added.sp i) (mulRound s) := by
    have observed : actual = latchEvents (base + 304#64) added.sp i := by
      rw [latchObs, show selected.pc = _ from place.latchPC, latchStack]
    rw [← observed]
    exact LinkedReplay.from latch (linkedOfLocal (checkStraightLine_permitted latchCode))
  have setup := LinkedReplay.from first (by decide +kernel)
  have fixedSetup : LinkedReplay added (maskTrace (base + 236#64) added.sp (scalarAddress added)) masked := by
    rw [← place.afterAddPC]
    exact setup
  have fixedChoice : LinkedReplay masked (selectLoopTrace (base + 264#64) added.sp 16) selected := by
    rw [← storedPC, ← show masked.sp = added.sp from mask.stack]
    exact LinkedReplay.from choice (linkedOfLocal (selectForms 16))
  exact (fixedSetup.append fixedChoice).append branch

private theorem selectLoop_count (pc sp : Word) (n : Nat) :
    (selectLoopTrace pc sp n).length ≤ n * 16 := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [selectLoopTrace]
    split
    · rename_i fits
      have size : (selectTrace pc sp ⟨n, fits⟩).length ≤ 16 := by change 10 ≤ 16; decide
      rw [List.length_append]
      omega
    · omega

theorem mulTail_linkedTracePublic_count {base s t} (left : MulRoundPlacement base s) (right : MulRoundPlacement base t)
    (i : Fin 256) (countS : (mulAdded s).readReg64 .x21 = BitVec.ofNat 64 i.val)
    (countT : (mulAdded t).readReg64 .x21 = BitVec.ofNat 64 i.val)
    (stack : (mulAdded s).sp = (mulAdded t).sp)
    (pointer : scalarAddress (mulAdded s) = scalarAddress (mulAdded t)) :
    ∃ events, LinkedReplay (mulAdded s) events (mulRound s) ∧ LinkedReplay (mulAdded t) events (mulRound t) ∧ events.length ≤ 272 := by
  have same : mulTailEvents base s i = mulTailEvents base t i := by
    unfold mulTailEvents
    rw [stack, pointer]
  refine ⟨_, mulTail_linkedObserved left i countS, same.symm ▸ mulTail_linkedObserved right i countT, ?_⟩
  have count := selectLoop_count (base + 264#64) (mulAdded s).sp 16
  simp only [mulTailEvents, List.length_append, maskTrace, latchEvents, List.length_cons, List.length_nil]
  omega

set_option maxRecDepth 8192 in
theorem mulTail_linkedTracePublic {base s t} (left : MulRoundPlacement base s) (right : MulRoundPlacement base t)
    (i : Fin 256) (countS : (mulAdded s).readReg64 .x21 = BitVec.ofNat 64 i.val)
    (countT : (mulAdded t).readReg64 .x21 = BitVec.ofNat 64 i.val)
    (stack : (mulAdded s).sp = (mulAdded t).sp)
    (pointer : scalarAddress (mulAdded s) = scalarAddress (mulAdded t)) :
    ∃ events, LinkedReplay (mulAdded s) events (mulRound s) ∧ LinkedReplay (mulAdded t) events (mulRound t) := by
  obtain ⟨events, ps, pt, _⟩ := mulTail_linkedTracePublic_count left right i countS countT stack pointer
  exact ⟨events, ps, pt⟩

end Crypto.Ed25519.PublicKey.ARM64
