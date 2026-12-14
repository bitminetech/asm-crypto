import Proofs.BlsFp2Sqrt.X86ScalarPair
import Proofs.BlsFp2Sqrt.Montgomery

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpMul.X86_64.StandardCall (afterSave scratchRegion)
open Crypto.BlsFpInverse.X86_64.Standard (limbs_kept)
open Crypto.BlsFp2Inverse.X86_64 (spill_keeps spill_within)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion)
open Crypto.BlsFp2Mul.X86_64 (CapturedRegisters)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside read8_of_cell)
open Crypto.X86_64 (byteView byteView_read byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Square.X86_64 (words_view)

set_option maxRecDepth 18000

def workspace (initial current : Cpu) (j : Fin 4) := (readLimbs current.mem (slot initial j).base).value

theorem return_inside {base : Val} (c : Invocation base) (p : Val) :
    (nestedReturn c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1008+8 ≤ 1264; decide) p

theorem entry_cells {base : Val} {c : Invocation base} {i : Site} {s t : Cpu}
    (regs : Entered c i s t) (p : Val) (outside : ¬(nestedReturn c.cpu).Contains p) :
    (byteView t.mem).cells p = (byteView s.mem).cells p := by
  have valid : (nestedReturn c.cpu).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 1008+8 ≤ 1264; decide)
  have address : (workArea c.cpu).base - 8#64 = (nestedReturn c.cpu).base := regs.stack.symm.trans (nested_stack_base regs)
  rw [regs.memory, address, byteView_write64]
  exact write64_cells_outside _ _ _ _ (caller_outside_delta _ valid p outside)

structure ScalarEffect {base : Val} (c : Invocation base) (i : Site) (entry out : Cpu) (value : Nat) : Prop where
  result : workspace c.cpu out (destination i) = value
  live : out.ms = none
  pc : out.rip = resume i base
  pointers : Pointers c out
  firstFlag : out.regs.get .r12 = entry.regs.get .r12
  secondFlag : out.regs.get .r13 = entry.regs.get .r13
  frame : ∀ p, ¬(scratchRegion entry).Contains p → ¬(slot c.cpu (destination i)).Contains p →
    (byteView out.mem).cells p = (byteView entry.mem).cells p

theorem multiplication_effect {base : Val} {c : Invocation base} {i : Site} {s entry out : Cpu}
    {answer : Words} (kind : (site i).routine = .multiply) (r : Entered c i s entry)
    (effect : ProductResult entry out answer) :
    ScalarEffect c i entry out (BlsFpMul.referenceValue
      (readLimbs entry.mem (entry.regs.get .rdi)).value (readLimbs entry.mem (entry.regs.get .rsi)).value) := by
  have op := scalar_at r (.inl kind)
  have valid : (fieldRegion (entry.regs.get .rdx)).Valid := by
    rw [op.dst]
    exact slot_valid c _
  have field : FieldWrite (byteView (afterSave entry).mem) (byteView out.mem) (entry.regs.get .rdx) answer := by
    rw [effect.memory]
    exact FieldWrite.of_store _ _ _ valid
  have eq1 := limbs_kept _ _ _ (operand_readable c (site i).firstArg).extent (by rw [operand_size])
    (spill_keeps entry (scratch_room r) _ (scratch_operand r (site i).firstArg))
  have eq2 := limbs_kept _ _ _ (scalar_right_readable c i).extent (by rw [right_size])
    (spill_keeps entry (scratch_room r) _ (scratch_right r))
  have value := effect.value
  rw [op.lhs, op.rhs, eq1, eq2] at value
  have numerical : (readLimbs out.mem (entry.regs.get .rdx)).value = answer.value := by
    exact congrArg Words.value ((words_view out (entry.regs.get .rdx)).trans field.result)
  rw [op.dst] at numerical
  have stack : out.regs.get .rsp = (workArea c.cpu).base := by
    rw [effect.stack, r.stack, BitVec.sub_add_cancel]
  refine ⟨numerical.trans (by rw [op.lhs, op.rhs]; exact value), effect.live,
    effect.returns.trans (scalar_return r),
    ⟨stack, effect.rbp.trans r.input, effect.rbx.trans r.output, effect.r14.trans r.exponent⟩, effect.r12, effect.r13, ?_⟩
  · intro p away dst
    have apart : ¬(fieldRegion (entry.regs.get .rdx)).Contains p := by
      unfold fieldRegion
      rw [op.dst]
      exact dst
    exact (field.outside p apart).trans
      (BlsFpMul.X86_64.StandardCall.pushed_byte entry p (caller_outside_delta _ (scratch_room r) p away))

theorem addition_effect {base : Val} {c : Invocation base} {i : Site} {s entry out : Cpu}
    (kind : (site i).routine = .addition) (r : Entered c i s entry)
    (effect : BlsFp2Inverse.X86_64.AdditionResult entry out) (kept : AdditionRegisters entry out) :
    ScalarEffect c i entry out
      (((readLimbs entry.mem (entry.regs.get .rdi)).value + (readLimbs entry.mem (entry.regs.get .rsi)).value) % modulus) := by
  have op := scalar_at r (.inr kind)
  have numerical : (readLimbs out.mem (entry.regs.get .rdx)).value = effect.answer.value := by
    exact congrArg Words.value ((words_view out (entry.regs.get .rdx)).trans effect.effect.result)
  rw [op.dst] at numerical
  have stack : out.regs.get .rsp = (workArea c.cpu).base := by rw [effect.stack, r.stack, BitVec.sub_add_cancel]
  refine ⟨numerical.trans effect.value, effect.live, effect.returns.trans (scalar_return r), ?_, kept.right, kept.r13, ?_⟩
  · exact ⟨stack, kept.left.trans r.input, kept.out.trans r.output, kept.r14.trans r.exponent⟩
  · intro p _ dst
    apply effect.effect.outside
    unfold fieldRegion
    rw [op.dst]
    exact dst

end Crypto.BlsFp2Sqrt.X86_64
