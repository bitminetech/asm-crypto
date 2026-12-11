import Proofs.BlsFp12Conjugate.RISCVPath
import Proofs.BlsFp6NegStandard.RISCVTrace

namespace Crypto.BlsFp12Conjugate.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (observations observations_append runDecoded linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

abbrev SamePublic := Crypto.BlsFp6NegStandard.RISCV64.SamePublic

private theorem empty_regs (s t : CPU) : ∀ r ∈ ([] : List Reg) ++ [], s.reg r = t.reg r := by simp

private theorem stack_regs (s t : CPU) (sp : s.reg 2#5 = t.reg 2#5) :
    ∀ r ∈ ([2] : List Reg), s.reg r = t.reg r := by
  intro r member
  have only : r = 2#5 := by simpa using member
  subst r
  exact sp

private theorem entry_public {s t : CPU} (same : SamePublic s t) :
    observations prepare s = observations prepare t := by
  have sa : (runDecoded allocate s).pc = s.pc + 2#64 := (Crypto.BlsFp2NegStandard.RISCV64.after_allocate s).1
  have ta : (runDecoded allocate t).pc = t.pc + 2#64 := (Crypto.BlsFp2NegStandard.RISCV64.after_allocate t).1
  have ss : (runDecoded allocate s).reg 2#5 = savedBase s := (Crypto.BlsFp2NegStandard.RISCV64.after_allocate s).2
  have ts : (runDecoded allocate t).reg 2#5 = savedBase t := (Crypto.BlsFp2NegStandard.RISCV64.after_allocate t).2
  have start := sized_phase_public wrapper_accesses.1 (by decide +kernel) same.pc (empty_regs s t)
  have savedPC : (runDecoded allocate s).pc = (runDecoded allocate t).pc := by rw [sa, ta, same.pc]
  have savedSP : (runDecoded allocate s).reg 2#5 = (runDecoded allocate t).reg 2#5 := by
    rw [ss, ts, savedBase, savedBase, same.sp]
  have saved := sized_phase_public wrapper_accesses.2.1 (by decide +kernel) savedPC (stack_regs _ _ savedSP)
  rw [show prepare = allocate ++ saveAndPrepare by decide +kernel, observations_append, observations_append]
  exact congrArg₂ List.append start saved

private theorem word_public {u v : CPU} (pc : u.pc = v.pc)
    (src : u.reg 29#5 = v.reg 29#5) (dst : u.reg 30#5 = v.reg 30#5) :
    observations copyLoop u = observations copyLoop v := by
  have head := sized_phase_public copy_checks.2.2.1 (by decide +kernel) pc (by
    intro r h
    change r ∈ ([29,30] : List Reg) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact src
    · exact dst)
  have atBranch : (runDecoded copyData u).pc = (runDecoded copyData v).pc := by
    rw [linear_run_pc copyData u (by decide +kernel), linear_run_pc copyData v (by decide +kernel), pc]
  have tail := sized_phase_public copy_checks.2.2.2 (by decide +kernel) atBranch (empty_regs _ _)
  rw [copy_parts, observations_append, observations_append]
  exact congrArg₂ List.append head tail

attribute [local irreducible] entered runCopy

private theorem copies_public {s t : CPU} (a : Boundary s) (b : Boundary t) (same : SamePublic s t)
    (p : Entered s) (q : Entered t) (n : Nat) (fits : n ≤ 36) :
    loopObservations (entered s) n = loopObservations (entered t) n := by
  induction n with
  | zero => simp only [loopObservations]
  | succ n ih =>
    have u := copy_effect s a p n (by omega)
    have v := copy_effect t b q n (by omega)
    have pc : (runCopy (entered s) n).pc = (runCopy (entered t) n).pc := by
      rw [u.pc, v.pc, p.pc, q.pc, same.pc]
    have src : source (runCopy (entered s) n) = source (runCopy (entered t) n) := by
      rw [u.src, v.src, p.source, q.source]
      exact congrArg (· + BitVec.ofNat 64 (8*n)) same.left
    have dst : target (runCopy (entered s) n) = target (runCopy (entered t) n) := by
      rw [u.dst, v.dst, p.target, q.target]
      exact congrArg (· + BitVec.ofNat 64 (8*n)) same.output
    simp only [loopObservations]
    exact congrArg₂ List.append (ih (by omega)) (word_public pc src dst)

private theorem child_public {s t : CPU} (same : SamePublic s t) (p : Prepared s) (q : Prepared t) :
    SamePublic (child s) (child t) := by
  constructor
  · rw [child_pc s p, child_pc t q, calleeAddr, calleeAddr, same.pc]
  · rw [child_reg s 2#5 (by decide), child_reg t 2#5 (by decide), p.stack, q.stack, savedBase, savedBase, same.sp]
  · rw [child_link s p, child_link t q, same.pc]
  · rw [child_reg s 11#5 (by decide), child_reg t 11#5 (by decide)]
    exact p.target.trans ((congrArg highAddress same.output).trans q.target.symm)
  · rw [child_reg s 10#5 (by decide), child_reg t 10#5 (by decide)]
    exact p.source.trans ((congrArg highAddress same.left).trans q.source.symm)

private theorem return_public {u v : CPU} (pc : u.pc = v.pc) (sp : u.reg 2#5 = v.reg 2#5) :
    observations ((callerLeave 0).map Crypto.AES128CTR.RISCV64.Op.core) u =
      observations ((callerLeave 0).map Crypto.AES128CTR.RISCV64.Op.core) v := by
  have loads := sized_phase_public wrapper_accesses.2.2.2.2.1 (by decide +kernel) pc (stack_regs _ _ sp)
  have retPC : (runDecoded restoreSlots u).pc = (runDecoded restoreSlots v).pc := by
    rw [linear_run_pc restoreSlots u (by decide +kernel), linear_run_pc restoreSlots v (by decide +kernel), pc]
  have ret := sized_phase_public wrapper_accesses.2.2.2.2.2 (by decide +kernel) retPC (empty_regs _ _)
  rw [show (callerLeave 0).map Crypto.AES128CTR.RISCV64.Op.core = restoreSlots ++ finish by decide +kernel,
    observations_append, observations_append]
  exact congrArg₂ List.append loads ret

set_option maxHeartbeats 7000000 in
theorem public_trace {s t : CPU} (a : Boundary s) (b : Boundary t) (same : SamePublic s t) :
    observation s = observation t := by
  have p := entered_effect s
  have q := entered_effect t
  have ps := prepare_effect s a.outputValid a.sourceValid (Or.inr a.separate) p
  have pt := prepare_effect t b.outputValid b.sourceValid (Or.inr b.separate) q
  have rs := ready_callee s a ps
  have rt := ready_callee t b pt
  have ds := after_neg s rs
  have dt := after_neg t rt
  have copiedPC : (copied s).pc = (copied t).pc := by
    unfold copied
    rw [(copy_effect s a p 36 (by decide)).pc, (copy_effect t b q 36 (by decide)).pc, p.pc, q.pc, same.pc]
  have prepPC : (prepared s).pc = (prepared t).pc := by rw [ps.pc, pt.pc, same.pc]
  have args := sized_phase_public wrapper_accesses.2.2.1 (by decide +kernel) copiedPC (empty_regs _ _)
  have jump := sized_phase_public wrapper_accesses.2.2.2.1 (by decide +kernel) prepPC (empty_regs _ _)
  have inner := Crypto.BlsFp6NegStandard.RISCV64.public_trace rs.boundary rt.boundary (child_public same ps pt)
  have returnPC : (afterNeg s).pc = (afterNeg t).pc := by
    rw [after_pc s ps ds, after_pc t pt dt, same.pc]
  have returnSP : (afterNeg s).reg 2#5 = (afterNeg t).reg 2#5 := by
    rw [after_stack s ps ds, after_stack t pt dt, savedBase, savedBase, same.sp]
  have ret := return_public returnPC returnSP
  simp only [observation, entry_public same, copies_public a b same p q 36 (by decide), args, jump, inner, ret]

end Crypto.BlsFp12Conjugate.RISCV64
