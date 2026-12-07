import Proofs.BlsFp2Sqrt.RISCVDeltaStage

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsFpNeg (modulus)
open Crypto.AES128CTR.RISCV64 (observations_length)

structure InverseUpdated {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  next : AtCall c 11 out
  numerical : workspace c.cpu out 0 = fromFp ((toFp (workspace c.cpu s 1)).inverse)
  mask : out.reg 8#5 = s.reg 8#5
  tag : out.reg 19#5 = s.reg 19#5
  frame : ∀ p, ¬(childFrame c.cpu).Contains p → ¬(slot c.cpu 0).Contains p → out.mem.cells p = s.mem.cells p

theorem run_inverse {base : Addr} {c d : Invocation base} (pub : SamePublic c d) {s t : CPU}
    (a : AtCall c 10 s) (b : AtCall d 10 t) (u : workspace c.cpu s 1 < modulus) (v : workspace d.cpu t 1 < modulus) :
    ∃ x y events, events.length ≤ 407000 ∧ Native c s events x ∧ Native d t events y ∧ InverseUpdated c s x ∧ InverseUpdated d t y := by
  obtain ⟨headS, ctxS, regsS⟩ := invoke_run 10 a.pc a.pointers a.context
  obtain ⟨headT, ctxT, regsT⟩ := invoke_run 10 b.pc b.pointers b.context
  have safeS : workspace c.cpu (entered 10 s) 1 < modulus := by
    simpa only [workspace, regsS.memory] using u
  have safeT : workspace d.cpu (entered 10 t) 1 < modulus := by
    simpa only [workspace, regsT.memory] using v
  obtain ⟨x,y,trail,bound,nextS,nextT,valS,valT⟩ := inverse_pair pub regsS regsT ctxS ctxT safeS safeT
  have setup : invokeObservations 10 s = invokeObservations 10 t := prepare_public 10 a.pc b.pc
  rw [← setup] at headT
  have finish {k : Invocation base} {before after : CPU} (regs : Entered k 10 before (entered 10 before))
      (val : InverseResult k (entered 10 before) after) : InverseUpdated k before after := by
    have numeric : workspace k.cpu after 0 = fromFp ((toFp (workspace k.cpu (entered 10 before) 1)).inverse) := val.value
    simp only [workspace, regs.memory] at numeric
    exact ⟨⟨val.returns, val.pointers, val.context⟩, numeric,
      val.keptMask.trans (invoke_kept 10 before 8 (by decide)), val.keptTag.trans (invoke_kept 10 before 19 (by decide)),
      fun p child result => (val.frame p child result).trans (congrArg (fun m : Arm64.Memory => m.cells p) regs.memory)⟩
  refine ⟨x,y,_,?_,.append headS nextS,.append headT nextT,finish regsS valS,finish regsT valT⟩
  rw [List.length_append, invokeObservations, observations_length]
  exact Nat.le_trans (Nat.add_le_add_left bound _) (by decide +kernel)

theorem InverseUpdated.input {base : Addr} {c : Invocation base} {s t : CPU}
    (ready : InverseUpdated c s t) (steady : BodyMemory c s) : BodyMemory c t :=
  ⟨fun p h => (ready.frame p
    (fun w => c.stackInput p ⟨child_inside c p w,h⟩)
    (fun w => c.stackInput p ⟨slot_inside c 0 w,h⟩)).trans (steady.input p h),
    fun p child slots => (ready.frame p child (slots 0)).trans (steady.frame p child slots)⟩

theorem InverseUpdated.saved {base : Addr} {c : Invocation base} {s t : CPU}
    (ready : InverseUpdated c s t) (j : Fin 4) (other : (0 : Fin 4) ≠ j) :
    workspace c.cpu t j = workspace c.cpu s j :=
  keep_workspace j (fun p h => ready.frame p (fun w => child_disjoint_slot c j p ⟨w,h⟩)
    (fun w => distinct_slots c other p ⟨w,h⟩))

end Crypto.BlsFp2Sqrt.RISCV64
