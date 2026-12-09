import Proofs.BlsG1Double.RISCVStandardStageWindows
import Proofs.BlsFpAdd.RISCVStandardEntry
import Proofs.BlsFpSub.RISCVStandardEntry
import Proofs.BlsFpMul.RISCVStandardCode
import Proofs.BlsFp2Mul.RISCVScalarRegisters

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.Baseline (Region)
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
  | input i =>
    exact ⟨inputSlot_valid valid i,rfl,fun p h => valid.spillInput p ⟨h.1,inputSlot_inside valid i p h.2⟩⟩
  | temporary i =>
    exact ⟨workSlot_valid valid i,rfl,fun p h => valid.spillWork p ⟨h.1,workSlot_inside valid i p h.2⟩⟩

theorem operand_alias {l : Layout} (valid : l.Valid) (output : Fin 10) (operand : Operand) :
    (workSlot l output).base = (operand.region l).base ∨ (workSlot l output).Disjoint (operand.region l) := by
  cases operand with
  | input i =>
    exact .inr (fun p h => valid.inputWork p ⟨inputSlot_inside valid i p h.2,workSlot_inside valid output p h.1⟩)
  | temporary i =>
    by_cases same : output = i
    · exact .inl (by rw [same]; rfl)
    · exact .inr (workSlots_disjoint valid output i same)


theorem operand_output_disjoint {layout : Layout} (valid : layout.Valid) (operand : Operand) (output : Fin 10)
    (different : operand ≠ .temporary output) : (operand.region layout).Disjoint (workSlot layout output) := by
  cases operand with
  | input i =>
    intro p hit
    exact valid.inputWork p ⟨inputSlot_inside valid i p hit.1, workSlot_inside valid output p hit.2⟩
  | temporary i =>
    exact workSlots_disjoint valid i output (by intro eq; apply different; cases eq; rfl)

end Crypto.BlsG1Double.Standard.RISCV64
