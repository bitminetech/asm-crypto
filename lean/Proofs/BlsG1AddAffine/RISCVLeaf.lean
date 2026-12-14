import Proofs.BlsG1AddAffine.RISCVStageWindows
import Proofs.BlsFpAdd.RISCVStandardEntry
import Proofs.BlsFpSub.RISCVStandardEntry
import Proofs.BlsFpMul.RISCVStandardCode
import Proofs.BlsFp2Mul.RISCVScalarRegisters

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.Baseline (Region)
open Crypto.BlsG1Double (Operation)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpNeg (Words modulus modulusWords ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2Mul (FieldWrite fieldValue)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

attribute [local irreducible] runDecoded readWords Crypto.BlsFpNeg.Words.value Crypto.Poly1305.RISCV64.execute

def imageFor : Operation → Image
  | .add => .addition
  | .sub => .subtract
  | .mul => .montgomery

def leafCode : Operation → List Op
  | .add => Crypto.BlsFpAdd.RISCV64.Standard.fullCode
  | .sub => Crypto.BlsFpSub.RISCV64.Standard.fullCode
  | .mul => Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.map .core

structure AtLeaf (initial : CPU) (stage : Stage) (s : CPU) : Prop where
  pc : s.pc = (imageFor stage.operation).addr initial
  destination : s.reg 12 = (workSlot (layout initial) stage.output).base
  left : s.reg 10 = (stage.left.region (layout initial)).base
  right : s.reg 11 = (stage.right.region (layout initial)).base
  stack : s.reg 2 = (layout initial).work

structure Pool (start s : CPU) : Prop where
  words : readLimbs s.mem (poolRegion start .mul).base = modulusWords
  inverse : s.mem.read64 ((poolRegion start .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem leaf_result {l : Layout} {stage : Stage} {s out : CPU} {backing : Crypto.RISCV64.Memory} {answer : Words}
    (valid : l.Valid) (dst : s.reg 12 = (workSlot l stage.output).base)
    (memory : out.mem = writeWords backing (s.reg 12) answer)
    (frame : ∀ p, ¬l.spill.Contains p → backing.cells p = s.mem.cells p)
    (value : answer.value = stage.operation.residue (operandValue l s.mem stage.left) (operandValue l s.mem stage.right)) :
    StageEffect l stage s.mem out.mem := by
  rw [dst] at memory
  have stores : FieldWrite backing out.mem (workSlot l stage.output).base answer := by
    rw [memory]
    exact FieldWrite.of_store _ _ _ (workSlot_valid valid _)
  refine ⟨?_,fun p noSpill noResult => (stores.outside p noResult).trans (frame p noSpill)⟩
  unfold temporaryValue fieldValue
  rw [stores.result]
  exact value

theorem operand_extent {l : Layout} (valid : l.Valid) (operand : Operand) :
    (operand.region l).Valid ∧ (operand.region l).bytes = 48 ∧ l.spill.Disjoint (operand.region l) := by
  cases operand with
  | first i =>
    exact ⟨inputSlot_valid valid false i,rfl,fun p h => valid.spillInput false p ⟨h.1,inputSlot_inside valid false i p h.2⟩⟩
  | second i =>
    exact ⟨inputSlot_valid valid true i,rfl,fun p h => valid.spillInput true p ⟨h.1,inputSlot_inside valid true i p h.2⟩⟩
  | temporary i =>
    exact ⟨workSlot_valid valid i,rfl,fun p h => valid.spillWork p ⟨h.1,workSlot_inside valid i p h.2⟩⟩

theorem operand_alias {l : Layout} (valid : l.Valid) (output : Fin 13) (operand : Operand) :
    (workSlot l output).base = (operand.region l).base ∨ (workSlot l output).Disjoint (operand.region l) := by
  cases operand with
  | first i =>
    exact .inr (fun p h => valid.inputWork false p ⟨inputSlot_inside valid false i p h.2,workSlot_inside valid output p h.1⟩)
  | second i =>
    exact .inr (fun p h => valid.inputWork true p ⟨inputSlot_inside valid true i p h.2,workSlot_inside valid output p h.1⟩)
  | temporary i =>
    by_cases same : output = i
    · exact .inl (by rw [same]; rfl)
    · exact .inr (workSlots_disjoint valid output i same)

theorem output_disjoint {l : Layout} (valid : l.Valid) (out : Fin 13) (operand : Operand)
    (different : operand ≠ .temporary out) : (workSlot l out).Disjoint (operand.region l) := by
  cases operand with
  | first i =>
    intro p hit
    exact valid.inputWork false p ⟨inputSlot_inside valid false i p hit.2, workSlot_inside valid out p hit.1⟩
  | second i =>
    intro p hit
    exact valid.inputWork true p ⟨inputSlot_inside valid true i p hit.2, workSlot_inside valid out p hit.1⟩
  | temporary i =>
    have diff : out ≠ i := by
      intro eq
      apply different
      subst i
      rfl
    exact workSlots_disjoint valid out i diff

theorem operand_output_disjoint {layout : Layout} (valid : layout.Valid) (operand : Operand) (output : Fin 13)
    (different : operand ≠ .temporary output) : (operand.region layout).Disjoint (workSlot layout output) := by
  intro p hit
  exact output_disjoint valid output operand different p ⟨hit.2, hit.1⟩

end Crypto.BlsG1AddAffine.RISCV64
