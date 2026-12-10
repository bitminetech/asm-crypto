import Proofs.BlsG1Add.X86ADXResources
import Proofs.BlsFp2Mul.ScalarMemory

set_option autoImplicit false

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64 (layout)
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFp2Mul (FieldWrite fieldValue)

structure AtLeaf (l : Layout) (stage : Stage) (s : Cpu) : Prop where
  destination : s.regs.get .rdx = (workSlot l stage.output).base
  left : s.regs.get .rdi = (stage.left.region l).base
  right : s.regs.get .rsi = (stage.right.region l).base
  first : s.regs.get .rbx = l.first
  second : s.regs.get .rbp = l.second
  output : s.regs.get .r12 = l.destination
  stack : s.regs.get .rsp = l.work - 8#64

theorem child_effect {l : Layout} {stage : Stage} {s out : Cpu} {backing : Arm64.Memory} {answer : Words}
    (valid : l.Valid) (dst : s.regs.get .rdx = (workSlot l stage.output).base)
    (memory : byteView out.mem = writeWords backing (s.regs.get .rdx) answer)
    (frame : ∀ p, ¬l.spill.Contains p → backing.cells p = (byteView s.mem).cells p)
    (value : answer.value = stage.operation.residue (operandValue l (byteView s.mem) stage.left)
      (operandValue l (byteView s.mem) stage.right)) :
    StageEffect l stage (byteView s.mem) (byteView out.mem) := by
  rw [dst] at memory
  have stores : FieldWrite backing (byteView out.mem) (workSlot l stage.output).base answer := by
    rw [memory]
    exact FieldWrite.of_store _ _ _ (workSlot_valid valid _)
  refine ⟨?_, fun p noSpill noResult => (stores.outside p noResult).trans (frame p noSpill)⟩
  unfold temporaryValue fieldValue
  rw [stores.result]
  exact value

theorem operand_output_disjoint {l : Layout} (valid : l.Valid) (operand : Operand) (output : Fin 15)
    (different : operand ≠ .temporary output) : (operand.region l).Disjoint (workSlot l output) := by
  cases operand with
  | first i =>
    intro p hit
    exact valid.inputWork false p ⟨inputSlot_inside valid false i p hit.1, workSlot_inside valid output p hit.2⟩
  | second i =>
    intro p hit
    exact valid.inputWork true p ⟨inputSlot_inside valid true i p hit.1, workSlot_inside valid output p hit.2⟩
  | temporary i =>
    exact workSlots_disjoint valid i output (by intro eq; apply different; cases eq; rfl)

end Crypto.BlsG1Add.Standard.X86_64.ADX
