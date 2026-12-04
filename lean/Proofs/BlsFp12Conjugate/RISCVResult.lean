import Proofs.BlsFp12Conjugate.RISCVInvocation

namespace Crypto.BlsFp12Conjugate.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)

attribute [local irreducible] complete afterNeg child

set_option maxRecDepth 18000

private theorem serial_low (s : CPU) (b : Boundary s) (p : Prepared s)
    (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s)) :
    readFp6 (afterNeg s).mem (output s) = readFp6 s.mem (input s) := by
  calc
    _ = readFp6 (child s).mem (output s) := by
      apply readFp6_agree _ _ _ (low_valid b.outputValid)
      intro addr inside
      have held := held_low inside
      exact keeps_byte s ready done addr
        (fun hit => low_high_separate b.outputValid (Or.inl rfl) addr ⟨inside, hit⟩)
        (fun hit => b.stackOutput addr ⟨inner_inside s b hit, held⟩)
    _ = readFp6 (frameMemory s) (input s) := by
      rw [child_mem s p]
      exact copied_fp6 _ _ _
    _ = _ := by
      apply readFp6_agree _ _ _ (low_valid b.sourceValid)
      intro addr inside
      exact spilled_cells s b addr (fun hit => b.stackInput addr ⟨outer_inside s b hit, held_low inside⟩)

private theorem serial_high (s : CPU) (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s)) :
    readFp6 (afterNeg s).mem (highAddress (output s)) =
      Crypto.BlsFp6Neg.negateCoefficients (readFp6 s.mem (highAddress (input s))) := by
  rw [← readFp6_common (afterNeg s).mem, ← readFp6_common s.mem]
  change Crypto.BlsFp6Neg.readFp6 (afterNeg s).mem (high (output s)).base =
    Crypto.BlsFp6Neg.negateCoefficients (Crypto.BlsFp6Neg.readFp6 s.mem (highAddress (input s)))
  rw [← ready.target, ← ready.words]
  have src := congrArg Region.base ready.source
  change (Crypto.BlsFp6Neg.RISCV64.left (child s)).base = highAddress (input s) at src
  rw [← src]
  exact done.words

theorem serial_value (s : CPU) (b : Boundary s) (p : Prepared s) (ready : CalleeReady s)
    (done : Fp6Outcome (child s) (afterNeg s)) (fin : SerialABI s) :
    (readLimbs (complete s).mem (output s)).values = reference (readLimbs s.mem (input s)).bytes := by
  rw [fin.memory]
  simp only [readLimbs, Limbs.values, Limbs.bytes, reference]
  rw [readFp6_common (afterNeg s).mem, readFp6_common (afterNeg s).mem, readFp6_common s.mem, readFp6_common s.mem]
  rw [serial_low s b p ready done, serial_high s ready done]
  have valid : (readFp6 s.mem (highAddress (input s))).canonical := by
    rw [← readFp6_common]
    exact b.canonicalInput.2
  exact conjugate_values _ _ valid

theorem serial_outside (s : CPU) (b : Boundary s) (p : Prepared s) (ready : CalleeReady s)
    (done : Fp6Outcome (child s) (afterNeg s)) (fin : SerialABI s) (addr : Addr)
    (outside : ¬(scopeAt s).exclusive addr) : (complete s).mem.cells addr = s.mem.cells addr := by
  rw [fin.memory]
  have noDst : ¬(destination s).Contains addr := fun hit => outside (.inl hit)
  have noStack : ¬(stack s).Contains addr := fun hit => outside (.inr hit)
  exact (keeps_byte s ready done addr (fun hit => noDst (held_high b.outputValid hit))
    (fun hit => noStack (inner_inside s b hit))).trans
    (child_cells s b p addr noStack (fun hit => noDst (held_low hit)))

end Crypto.BlsFp12Conjugate.RISCV64
