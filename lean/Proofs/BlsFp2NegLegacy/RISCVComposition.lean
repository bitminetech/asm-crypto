import Proofs.BlsFp2NegLegacy.Lanes
import Proofs.BlsFp2NegLegacy.RISCVPhase
import Proofs.HMACSHA256.RISCV64Frame

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace Crypto.BlsFp2NegLegacy.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Add.ARM64 (readCoefficients)
open Crypto.HMACSHA256.RISCV64 (aligned_link)

private theorem shifted_even (base : Addr) (even : base.toNat % 2 = 0) :
    (base + 64#64).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

attribute [local irreducible] returned invoke

/-- Both scalar calls, starting after the wrapper has saved the original pointers. -/
theorem body_effect (s : CPU) (base : Addr) (even : base.toNat % 2 = 0)
    (pc : s.pc = base + 32#64)
    (h : Layout s.mem (s.reg 2#5) (s.reg 18#5) (s.reg 9#5) (pool base)) :
    Preconditions false base (s.reg 18#5 + 48#64) s ∧
    Preconditions true base (s.reg 9#5) (returned false s) ∧
    let out := returned true (returned false s)
    (readCoefficients out.mem (s.reg 9#5)).values =
      BlsFp2Neg.reference (readCoefficients s.mem (s.reg 18#5)).bytes := by
  have low : Preconditions false base (s.reg 18#5 + 48#64) s := by
    have apart := lane_apart h.output h.tableOutput false
    refine ⟨pc, h.scratch, ?_, ?_, lane_valid h.input true, h.constants, ?_,
      lane_apart h.input h.scratchInput true, h.scratchTable, ?_, h.pool, ?_⟩
    · simp only [operand, show offset false = 0#64 from rfl, BitVec.add_zero]
      exact lane_valid h.input false
    · simp only [result, show offset false = 0#64 from rfl, BitVec.add_zero]
      exact lane_valid h.output false
    · simp only [operand, show offset false = 0#64 from rfl, BitVec.add_zero]
      exact lane_apart h.input h.scratchInput false
    · simp only [result, show offset false = 0#64 from rfl, BitVec.add_zero]
      exact fun p hit => apart p ⟨hit.2, hit.1⟩
    · simp only [operand, show offset false = 0#64 from rfl, BitVec.add_zero]
      exact h.bound.1
  have table : Preconditions false base (pool base) s :=
    ⟨low.pc, low.scratch, low.input, low.output, h.constants, low.poolValid, low.separate,
      h.scratchTable, low.scratchPool, low.outputPool, low.constant, low.bound⟩
  obtain ⟨first, cursor, stack, dst, src⟩ := phase_effect false _ _ s low
  have constants := (phase_effect false _ _ s table).1
  simp only [operand, result, show offset false = 0#64 from rfl, BitVec.add_zero] at first constants
  have high : Preconditions true base (s.reg 9#5) (returned false s) := by
    refine ⟨cursor.trans (aligned_link _ (shifted_even base even)), ?_, ?_, ?_,
      lane_valid h.output false, h.constants, ?_, ?_, ?_, ?_, h.constant constants, ?_⟩
    · rw [stack]; exact h.scratch
    · rw [operand, src]; exact lane_valid h.input true
    · rw [result, dst]; exact lane_valid h.output true
    · rw [operand, src, stack]; exact lane_apart h.input h.scratchInput true
    · rw [stack]; exact lane_apart h.output h.scratchOutput false
    · rw [stack]; exact h.scratchTable
    · rw [result, dst]
      exact fun p hit => lane_apart h.output h.tableOutput true p ⟨hit.2, hit.1⟩
    · rw [operand, src]; exact h.upper first
  have last := (phase_effect true _ _ _ high).1
  rw [operand, result, stack, src, dst] at last
  exact ⟨low, high, reference_result h.output h.input h.overlap h.bound first last⟩

theorem body_result (s : CPU) (base : Addr) (even : base.toNat % 2 = 0)
    (pc : s.pc = base + 32#64)
    (h : Layout s.mem (s.reg 2#5) (s.reg 18#5) (s.reg 9#5) (pool base)) :
    let out := returned true (returned false s)
    (readCoefficients out.mem (s.reg 9#5)).values =
      BlsFp2Neg.reference (readCoefficients s.mem (s.reg 18#5)).bytes :=
  (body_effect s base even pc h).2.2

end Crypto.BlsFp2NegLegacy.RISCV64
