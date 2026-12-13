import Proofs.BlsFp6SubStandard.RISCVABI
import Proofs.BlsFp6SubStandard.RISCVClipped
import Proofs.BlsFp6SubStandard.RISCVTrace

namespace Crypto.BlsFp6SubStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg BorrowAgreement)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp6Sub (Coefficients)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

structure Result {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : (coefficients out (destination c.cpu)).values =
    ethlibReference (coefficients c.cpu (left c.cpu)).bytes (coefficients c.cpu (right c.cpu)).bytes
  decoded : decode (coefficients out (destination c.cpu)).values =
    ((decoded (coefficients c.cpu (left c.cpu))).1 - (decoded (coefficients c.cpu (right c.cpu))).1,
      (decoded (coefficients c.cpu (left c.cpu))).2.1 - (decoded (coefficients c.cpu (right c.cpu))).2.1,
      (decoded (coefficients c.cpu (left c.cpu))).2.2 - (decoded (coefficients c.cpu (right c.cpu))).2.2)
  canonical : (coefficients out (destination c.cpu)).canonical
  pc : out.pc = c.cpu.reg 1#5
  status : out.reg 10#5 = 0#64
  registers : ∀ r ∈ saved, out.reg r = c.cpu.reg r
  unchanged : ∀ p, (scope c.cpu).protected p → ¬ (scope c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

attribute [local irreducible] finish

theorem verified_result {base : Addr} (c : Call base) (r : Run c.cpu) {out : CPU}
    (held : BorrowAgreement (scope c.cpu).protected (finish c.cpu) out) : Result c out := by
  let a := coefficients c.cpu (left c.cpu)
  let b := coefficients c.cpu (right c.cpu)
  have ca : a.canonical := ⟨⟨c.leftCanonical 0 false, c.leftCanonical 0 true⟩,
    ⟨c.leftCanonical 1 false, c.leftCanonical 1 true⟩, ⟨c.leftCanonical 2 false, c.leftCanonical 2 true⟩⟩
  have cb : b.canonical := ⟨⟨c.rightCanonical 0 false, c.rightCanonical 0 true⟩,
    ⟨c.rightCanonical 1 false, c.rightCanonical 1 true⟩, ⟨c.rightCanonical 2 false, c.rightCanonical 2 true⟩⟩
  have word (i : Fin 3) (hi : Bool) :
      readLimbs out.mem (coefficient (destination c.cpu) i hi).base = sum c.cpu i hi := by
    have eq := read_words_same (finish c.cpu) out (coefficient (destination c.cpu) i hi) rfl
      (Crypto.BlsFp2SubStandard.RISCV64.lane_valid rfl (lane_valid rfl c.outExtent i) hi)
      (fun _ hit => (held.memory _ (.inr (.inr (lane_inside rfl c.outExtent i
        (Crypto.BlsFp2SubStandard.RISCV64.lane_inside rfl (lane_valid rfl c.outExtent i) hi hit))))).symm)
    exact eq.trans (r.words c.toResources i hi)
  have arithmetic : coefficients out (destination c.cpu) = Crypto.BlsFp6Sub.subtractCoefficients a b := by
    unfold coefficients Crypto.BlsFp6Sub.subtractCoefficients Crypto.BlsFp2Sub.subtractCoefficients a b
    rw [word 0 false,word 0 true,word 1 false,word 1 true,word 2 false,word 2 true]
    rfl
  have values : (coefficients out (destination c.cpu)).values = ethlibReference a.bytes b.bytes := by
    rw [arithmetic, ethlib_agreement a b ca cb]
    exact Crypto.BlsFp6Sub.coefficients_reference a b ca cb
  have reg (i : Reg) : out.reg i = (finish c.cpu).reg i := by simp only [CPU.reg, held.registers]
  refine ⟨values, ?_, output_canonical ca cb values, held.pc.symm.trans (r.pc c.toResources),
    (reg _).trans r.zero, fun i member => (reg i).trans (r.registers c.toResources i member), ?_⟩
  · rw [values]
    exact decoded_ethlib_agreement a b ca cb
  · intro p own outside
    exact (held.memory p own).symm.trans (r.frame c.toResources p outside)

end Crypto.BlsFp6SubStandard.RISCV64
