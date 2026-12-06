import Proofs.Ed25519PublicKey.ARM64MulFootprint
import Proofs.Ed25519PublicKey.ARM64PointInputBinding

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Ed25519.PublicKey (basePoint)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation DataArg RightArg)
open Crypto.Reference.SHA512Block (Word)

theorem doubleOperand (s : Arm64.State) : (mulDoubleEntry s).readReg64 .x1 = s.sp := by
  simp (config := {decide := true}) [mulDoubleEntry, mulDoubleSite, mulDoubleArgs, linkedBranch,
    runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem addOperands (s : Arm64.State) :
    let entry := linkedBranch (runDecoded mulAddArgs s) (448#64 - 232#64)
    entry.readReg64 .x1 = s.sp ∧ entry.readReg64 .x2 = s.sp + 256#64 := by
  simp (config := {decide := true}) [mulAddArgs, linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem pointAt_sameMemory {s t : Arm64.State} (p : Word) (same : s.mem = t.mem) :
    pointAt s p = pointAt t p := by
  unfold pointAt fieldAt
  rw [same]

private theorem doublingCoefficient (s : Arm64.State) : CoefficientReads .doubling s := by
  have onlyOperands : ∀ i : Fin (pointCallList .doubling).length,
      (match (PointOperation.doubling.callAt i.val).right with
        | .data _ => true
        | .twiceCoefficient => false) = true := by decide +kernel
  refine ⟨?_⟩
  intro i impossible
  have proof := onlyOperands i
  rw [impossible] at proof
  contradiction

attribute [local irreducible] mulDoubled mulAdded mulDoubleEntry mulAddEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem doubledBaseBinding {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    pointAt (mulDoubled s) (s.sp + 256#64) = pointAt s (s.sp + 256#64) := by
  apply pointAt_of_cells
  intro j
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 256 = 256#64 from rfl, ← BitVec.ofNat_add]
  exact doubled_above place data (256 + j.val) (by omega) (by have := j.isLt; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mulRound_operandBinding {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s)
    (coefficient : CoefficientReads .addition (mulAddEntry s))
    (readBase : (pointAt s (s.sp + 256#64)).point = basePoint) :
    MulRoundOperandData s basePoint := by
  have doubleSP := (mulDoubleEntry_geometry s).2
  have doubleInput : (mulDoubleEntry s).readReg64 .x1 =
      (mulDoubleEntry s).sp + BitVec.ofNat 64 0 := by
    rw [doubleOperand, doubleSP]
    simp
  have doubled := pointLeft_reads .doubling (mulDoubleEntry s) data.doubleFrame data.doubleCopy 0 (by decide) doubleInput
  have right : (mulAddEntry s).readReg64 .x1 = (mulDoubled s).sp ∧
      (mulAddEntry s).readReg64 .x2 = (mulDoubled s).sp + 256#64 := by
    unfold mulAddEntry mulAddSite
    exact addOperands (mulDoubled s)
  have addSP := (mulAddEntry_geometry s).2
  have leftInput : (mulAddEntry s).readReg64 .x1 =
      (mulAddEntry s).sp + BitVec.ofNat 64 0 := by rw [right.1, addSP]; simp
  have rightInput : (mulAddEntry s).readReg64 .x2 =
      (mulAddEntry s).sp + BitVec.ofNat 64 256 := by rw [right.2, addSP]
  have left := pointOperands_leftAddition (mulAddEntry s) data.addFrame data.addCopyLeft data.addCopyRight
    0 (by decide) leftInput
  have rhs := pointOperands_rightAddition (mulAddEntry s) data.addFrame data.addCopyLeft data.addCopyRight
    256 (by decide) rightInput
  have stack := mulCallee_stacks place data
  have doubleRead : stackPoint (pointOperands .doubling (mulDoubleEntry s)) 0 = pointAt s s.sp := by
    have copy : stackPoint (pointOperands .doubling (mulDoubleEntry s)) 0 = _ := doubled
    rw [copy, doubleSP, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact pointAt_sameMemory _ (double_entry_memory s)
  have addRead : stackPoint (pointOperands .addition (mulAddEntry s)) 0 = pointAt (mulDoubled s) (mulAdded s).sp := by
    rw [left, addSP, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, stack.2]
    exact pointAt_sameMemory _ (add_entry_memory s)
  have baseRead : stackPoint (pointOperands .addition (mulAddEntry s)) 128 = pointAt s (s.sp + 256#64) := by
    rw [rhs, addSP]
    exact (pointAt_sameMemory _ (add_entry_memory s)).trans (by rw [stack.1]; exact doubledBaseBinding place data)
  exact ⟨data, doublingCoefficient _, congrArg Crypto.Ed25519.PublicKey.PointWords.point doubleRead,
    coefficient, congrArg Crypto.Ed25519.PublicKey.PointWords.point addRead,
    (congrArg Crypto.Ed25519.PublicKey.PointWords.point baseRead).trans readBase,
    congrArg Crypto.Ed25519.PublicKey.PointWords.point
      (mulAdded_keepsUnselected place data.addFrame data.addCopyLeft data.addCopyRight data.addReturn)⟩

attribute [local irreducible] mulPrefix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem mulPrefix_operandBinding {base s} (place : PointMulPlacement base s)
    (resources : ∀ i < 256, MulRoundResources (mulPrefix s i))
    (coefficients : ∀ i < 256, CoefficientReads .addition (mulAddEntry (mulPrefix s i)))
    (initial : (pointAt (mulEntered s) ((mulEntered s).sp + 256#64)).point = basePoint) :
    ∀ i < 256, MulRoundOperandData (mulPrefix s i) basePoint := by
  intro i fit
  let mid := mulPrefix s i
  have primary := mulPrefix_keepsAbove place resources i (by omega) 256 (by decide) (by decide)
  have stack : mid.sp = (mulEntered s).sp := primary.1
  have carried : pointAt mid (mid.sp + 256#64) = pointAt (mulEntered s) ((mulEntered s).sp + 256#64) := by
    rw [stack]
    apply pointAt_of_cells
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 256 = 256#64 from rfl, ← BitVec.ofNat_add]
    exact (mulPrefix_keepsAbove place resources i (by omega) (256 + j.val)
      (by omega) (by have := j.isLt; omega)).2
  exact mulRound_operandBinding (place.round ⟨i, fit⟩) (resources i fit) (coefficients i fit)
    ((congrArg Crypto.Ed25519.PublicKey.PointWords.point carried).trans initial)

end Crypto.Ed25519.PublicKey.ARM64
