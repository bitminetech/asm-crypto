import Proofs.BlsFp2Inverse.X86ScalarCalls
import Proofs.BlsFp2Inverse.X86MulInputs

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.ARM64 (MemoryStep valueAt)
open Crypto.BlsFp2Mul (FieldWrite)
open Crypto.BlsFpNeg (modulus Words)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpMul.X86_64.StandardCall (afterSave scratchRegion pushed_byte)
open Crypto.ChaCha20.X86_64 (execute)

private theorem multiply_field_write {entry out : Cpu} {answer : Words}
    (result : MultiplyResult entry out answer) (valid : (Crypto.BlsFp2Mul.fieldRegion (entry.regs.get .rdx)).Valid) :
    FieldWrite (byteView (afterSave entry).mem) (byteView out.mem) (entry.regs.get .rdx) answer := by
  rw [result.memory]
  exact FieldWrite.of_store _ _ _ valid

private theorem multiply_value_formula (site : Site) (kind : site.operation = .multiply)
    (ops : ScalarOperators) (read : Slot → Nat) :
    site.eval ops read = ops.mul (read (leftSlot site)) (read (rightSlot site)) := by
  cases site <;> simp [Site.operation] at kind
  all_goals rfl

private theorem operand_before {base : Val} {c : Invocation fast base} {s : Cpu} {site : Site}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) (slot : Slot) (known : slot.tracked) :
    (readLimbs (afterSave (actualEntry fast site base s)).mem (slot.area (layout c.cpu)).base).value =
      valueAt (layout c.cpu) (byteView s.mem) slot := by
  have sp := (child_registers (fast := fast) site base ptrs live).nested
  rw [keep_mul_operand c sp slot known]
  exact entry_value (fast := fast) site ptrs live slot known

private theorem multiply_numeric {entry out : Cpu} {answer : Words} {x y : Nat}
    (result : MultiplyResult entry out answer)
    (left : (readLimbs (afterSave entry).mem (entry.regs.get .rdi)).value = x)
    (right : (readLimbs (afterSave entry).mem (entry.regs.get .rsi)).value = y) :
    answer.value = Crypto.BlsFpMul.referenceValue x y := by
  have numeric := result.value
  rw [left, right] at numeric
  exact numeric

private theorem multiply_site_value {base : Val} {c : Invocation fast base} {s : Cpu} {site : Site}
    (kind : site.operation = .multiply) (ptrs : WrapperPointers c.cpu s) (live : s.ms = none)
    {out : Cpu} {answer : Words} (result : MultiplyResult (actualEntry fast site base s) out answer) :
    answer.value = site.value (valueAt (layout c.cpu) (byteView s.mem)) := by
  have regs := child_registers (fast := fast) site base ptrs live
  have p := mul_pointers kind regs
  have trackedLeft := tracked_source site (leftSlot site) (mul_slots site kind).1
  have trackedRight := tracked_source site (rightSlot site) (mul_slots site kind).2
  rw [Site.value, multiply_value_formula _ kind]
  exact multiply_numeric result
    (by rw [p.left]; exact operand_before ptrs live _ trackedLeft)
    (by rw [p.right]; exact operand_before ptrs live _ trackedRight)

private theorem multiply_spill_keeps {base : Val} {c : Invocation fast base} {s : Cpu} {site : Site}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none)
    (p : Val) (away : ¬(nestedFrame c.cpu).Contains p) :
    (byteView (afterSave (actualEntry fast site base s)).mem).cells p = (byteView s.mem).cells p := by
  let entry := actualEntry fast site base s
  have stack := (child_registers (fast := fast) site base ptrs live).nested
  have notPushed : ¬(scratchRegion entry).Contains p := fun h =>
    away (multiply_frame_inside stack p (spill_within entry p h))
  have delta := Crypto.ARM64.Imported.caller_outside_delta _ (spill_valid (c := c) stack) p notPushed
  have same := pushed_byte entry p delta
  exact same.trans (entry_byte_view site ptrs live p away)

theorem multiply_memory {base : Val} {c : Invocation fast base} {s out : Cpu} {site : Site} {answer : Words}
    (kind : site.operation = .multiply) (ptrs : WrapperPointers c.cpu s) (live : s.ms = none)
    (result : MultiplyResult (actualEntry fast site base s) out answer) :
    MemoryStep (layout c.cpu) (nestedFrame c.cpu) site (byteView s.mem) (byteView out.mem) := by
  have regs := child_registers (fast := fast) site base ptrs live
  have p := mul_pointers kind regs
  have valid : (Crypto.BlsFp2Mul.fieldRegion ((actualEntry fast site base s).regs.get .rdx)).Valid := by
    rw [p.result, output_area]
    exact slot_valid (valid_layout c) _ (tracked_destination site)
  have effect := multiply_field_write result valid
  rw [p.result] at effect
  exact memory_step_of_field effect (multiply_site_value kind ptrs live result) (multiply_spill_keeps ptrs live)

theorem run_multiply_stage {base : Val} {c : Invocation fast base} {s : Cpu}
    (site : Site) (kind : site.operation = .multiply)
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) (ctx : CallContext c s)
    (pc : s.rip = base + BitVec.ofNat 64 (setupOffset site))
    (right : valueAt (layout c.cpu) (byteView s.mem) (rightSlot site) < modulus) :
    ∃ out setup child,
      Crypto.Poly1305.X86_64.Replay (codeBytes fast .wrapper) base c.authority s (arguments site) setup (actualArgs site s) ∧
      MulInputs fast (actualEntry fast site base s) (codeBase fast base .multiply) ∧
      child = mulObserve fast (actualEntry fast site base s) ∧
      LinkedReplay (family fast base) c.authority s (prefixTrace fast site s setup ++ child) out ∧
      Stage c site s out := by
  obtain ⟨setup, prep, leading⟩ := prepare c site (ctx.loaded .wrapper) live pc ptrs.work
  have childCtx := keep_context ctx leading
  have regs := child_registers (fast := fast) site base ptrs live
  have childRight : (readLimbs (actualEntry fast site base s).mem ((rightSlot site).area (layout c.cpu)).base).value <
      modulus := by
    rw [entry_value (fast := fast) site ptrs live _ (tracked_source site _ (mul_slots site kind).2)]
    exact right
  have input := multiply_inputs kind regs childCtx childRight
  obtain ⟨child, answer, run, result, events⟩ := multiply_run kind regs childCtx input
  have whole := leading.append run
  exact ⟨_, setup, child, prep, input, events, whole,
    finish_scalar ptrs live ctx whole result.returns result.stack result.rbp result.rbx result.live
      (multiply_memory kind ptrs live result)⟩

end Crypto.BlsFp2Inverse.X86_64
