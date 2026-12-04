import Proofs.BlsFp12Conjugate.X86Serial

namespace Crypto.BlsFp12Conjugate.X86_64

open X86
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

attribute [local irreducible] complete afterNeg child prepared

private theorem serial_low (s : Cpu) (b : Boundary s) (p : Prepared s (prepared s))
    (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s)) :
    readFp6 (byteView (afterNeg s).mem) (output s) = readFp6 (byteView s.mem) (input s) := by
  calc
    _ = readFp6 (copyWords (byteView (pushedMemory s 6)) (output s) (input s) 36) (output s) := by
      apply readFp6_agree _ _ _ (low_valid b.outputValid)
      intro addr inside
      have lowHeld := held_low inside
      have outsideStack : ¬(stack s).Contains addr := fun hit => b.stackOutput addr ⟨hit, lowHeld⟩
      have outsideHigh : ¬(high (output s)).Contains addr :=
        fun hit => low_high_separate b.outputValid (Or.inl rfl) addr ⟨inside, hit⟩
      apply (keeps_byte s ready done addr outsideHigh
        (fun hit => outsideStack (nested_stack_in_stack s b addr hit))).trans
      have valid := slice_valid (stack s) 128 8 b.stackValid
        (by change 128 + 8 ≤ 192; decide) (by decide)
      have away : 8 ≤ (addr - (nestedLink s).base).toNat := caller_outside_delta _ valid addr
        (fun hit => outsideStack (nested_link_in_stack s b addr hit))
      rw [child_mem s p, write64_cells_outside _ _ _ _ away]
    _ = readFp6 (byteView (pushedMemory s 6)) (input s) := copied_fp6 _ _ _
    _ = _ := by
      apply readFp6_agree _ _ _ (low_valid b.sourceValid)
      intro addr inside
      exact frame_cells s b addr (fun hit => b.stackInput addr ⟨saved_in_stack s b addr hit, held_low inside⟩)

private theorem serial_high (s : Cpu) (ready : CalleeReady s)
    (done : Fp6Outcome (child s) (afterNeg s)) :
    readFp6 (byteView (afterNeg s).mem) (highAddress (output s)) =
      Crypto.BlsFp6Neg.negateCoefficients (readFp6 (byteView s.mem) (highAddress (input s))) := by
  rw [← readFp6_common (byteView (afterNeg s).mem), ← readFp6_common (byteView s.mem)]
  rw [← ready.target, ← ready.inputWords, ← ready.source]
  exact done.words

set_option maxRecDepth 12000 in
theorem serial_value (s : Cpu) (b : Boundary s) (p : Prepared s (prepared s))
    (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s)) (fin : SerialABI s) :
    (readLimbs (byteView (complete s).mem) (output s)).values =
      reference (readLimbs (byteView s.mem) (input s)).bytes := by
  rw [fin.memory]
  simp only [readLimbs, Limbs.values, Limbs.bytes, reference]
  rw [readFp6_common (byteView (afterNeg s).mem), readFp6_common (byteView (afterNeg s).mem),
    readFp6_common (byteView s.mem), readFp6_common (byteView s.mem)]
  rw [serial_low s b p ready done, serial_high s ready done]
  have valid : (readFp6 (byteView s.mem) (highAddress (input s))).canonical := by
    rw [← readFp6_common]
    exact b.canonicalInput.2
  exact conjugate_values _ _ valid

theorem serial_outside (s : Cpu) (b : Boundary s) (p : Prepared s (prepared s))
    (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s)) (fin : SerialABI s)
    (addr : Val) (outside : ¬(scopeAt s).exclusive addr) :
    (byteView (complete s).mem).cells addr = (byteView s.mem).cells addr := by
  rw [fin.memory]
  have noOutput : ¬(whole (output s)).Contains addr := fun hit => outside (.inl hit)
  have noStack : ¬(stack s).Contains addr := fun hit => outside (.inr hit)
  exact (keeps_byte s ready done addr (fun hit => noOutput (held_high b.outputValid hit))
    (fun hit => noStack (nested_stack_in_stack s b addr hit))).trans
    (child_cells s b p addr noStack (fun hit => noOutput (held_low hit)))

end Crypto.BlsFp12Conjugate.X86_64
