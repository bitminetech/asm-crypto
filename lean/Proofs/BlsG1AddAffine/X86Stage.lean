import Proofs.BlsG1AddAffine.X86Resources
import Proofs.BlsFp2Mul.X86ScalarResult

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG1AddAffine.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Double (Operation)
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Mul.X86_64 (ScalarResult backingMemory words_view)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)

def scalarOperation : Operation → Crypto.BlsFp2Mul.Operation
  | .add => .add
  | .sub => .subtract
  | .mul => .multiply

theorem operation_repr (operation : Operation) (a b : Nat) :
    (scalarOperation operation).compute a b = operation.residue a b := by
  cases operation <;> rfl

structure AtLeaf (l : Layout) (stage : Stage) (s : Cpu) : Prop where
  destination : s.regs.get .rdi = (workSlot l stage.output).base
  left : s.regs.get .rsi = (stage.left.region l).base
  right : s.regs.get .rdx = (stage.right.region l).base
  first : s.regs.get .rbp = l.first
  second : s.regs.get .r12 = l.second
  output : s.regs.get .rbx = l.destination
  stack : s.regs.get .rsp = l.work-8#64

theorem scalar_to_stage {l : Layout} {stage : Stage} {before entered out : Cpu}
    (place : AtLeaf l stage entered) (valid : l.Valid)
    (effect : ScalarResult (scalarOperation stage.operation) entered out)
    (beforeEntry : ∀ p, ¬l.spill.Contains p →
      (byteView entered.mem).cells p = (byteView before.mem).cells p)
    (backing : ∀ p, ¬l.spill.Contains p →
      (backingMemory (scalarOperation stage.operation) entered).cells p = (byteView before.mem).cells p) :
    StageEffect l stage (byteView before.mem) (byteView out.mem) := by
  have write := effect.effect
  rw [place.destination] at write
  refine ⟨?_, fun p noSpill outside => (write.outside p outside).trans (backing p noSpill)⟩
  have operand (a : Operand) :
      fieldValue (byteView entered.mem) (a.region l).base = fieldValue (byteView before.mem) (a.region l).base := by
    unfold fieldValue
    apply congrArg Words.value
    cases a with
    | first i =>
      apply read_field_agree _ (inputSlot_valid valid false i)
      intro p inside
      exact beforeEntry p (fun hit => valid.spillInput false p ⟨hit, inputSlot_inside valid false i p inside⟩)
    | second i =>
      apply read_field_agree _ (inputSlot_valid valid true i)
      intro p inside
      exact beforeEntry p (fun hit => valid.spillInput true p ⟨hit, inputSlot_inside valid true i p inside⟩)
    | temporary i =>
      apply read_field_agree _ (workSlot_valid valid i)
      intro p inside
      exact beforeEntry p (fun hit => valid.spillWork p ⟨hit, workSlot_inside valid i p inside⟩)
  have value := effect.value
  rw [operation_repr, words_view, words_view, place.left, place.right] at value
  change effect.words.value = stage.operation.residue
    (fieldValue (byteView entered.mem) (stage.left.region l).base)
    (fieldValue (byteView entered.mem) (stage.right.region l).base) at value
  rw [operand stage.left, operand stage.right] at value
  change fieldValue (byteView out.mem) (workSlot l stage.output).base = _
  unfold fieldValue
  rw [write.result]
  exact value

end Crypto.BlsG1AddAffine.X86_64
