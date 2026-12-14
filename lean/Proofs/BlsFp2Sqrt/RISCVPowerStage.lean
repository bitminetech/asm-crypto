import Proofs.BlsFp2Sqrt.RISCVFlow

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.AES128CTR.RISCV64 (observations_length)

/-- Both call sites use the same pinned exponent bytes and put their result in a distinct slot. -/
structure PowerSite (i : Site) (j : Fin 4) : Prop where
  selects : (i = 3 ∧ j = 0) ∨ (i = 7 ∧ j = 2)

theorem power_stage {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    {i : Site} {j : Fin 4} (point : PowerSite i j) {s t : CPU}
    (a : AtCall c i s) (b : AtCall d i t)
    (reducedS : workspace c.cpu s 1 < modulus) (reducedT : workspace d.cpu t 1 < modulus) :
    ∃ x y events, events.length ≤ (invokeCode i).length + BlsFpPow.RISCV64.Standard.instructionBound ∧
      Native c s events x ∧ Native d t events y ∧
      x.pc = resume i base ∧ y.pc = resume i base ∧
      SqrtPowerResult c j (entered i s) x ∧ SqrtPowerResult d j (entered i t) y := by
  obtain ⟨headS, hs, eS⟩ := invoke_run i a.pc a.pointers a.context
  obtain ⟨headT, ht, eT⟩ := invoke_run i b.pc b.pointers b.context
  have location {z : Invocation base} {before entry : CPU} (entered : Entered z i before entry)
      (reduced : workspace z.cpu before 1 < modulus) : PowerAt z entry j := by
    have limb : workspace z.cpu entry 1 < modulus := by simpa only [workspace, entered.memory] using reduced
    rcases point.selects with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact norm_power_at entered limb
    · exact delta_power_at entered limb
  obtain ⟨x, y, events, count, tailS, tailT, vS, vT⟩ :=
    sqrt_power_pair same (location eS reducedS) (location eT reducedT)
      eS.pointers eT.pointers hs ht (eS.link.trans eT.link.symm)
  have common : invokeObservations i s = invokeObservations i t := prepare_public i a.pc b.pc
  rw [← common] at headT
  refine ⟨x, y, _, ?_, .append headS tailS, .append headT tailT,
    vS.result.returns.trans eS.link, vT.result.returns.trans eT.link, vS, vT⟩
  rw [List.length_append, invokeObservations, observations_length]
  exact Nat.add_le_add_left count _

end Crypto.BlsFp2Sqrt.RISCV64
