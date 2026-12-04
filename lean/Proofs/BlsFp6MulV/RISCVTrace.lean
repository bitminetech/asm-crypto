import Proofs.BlsFp6MulV.RISCVPath

namespace Crypto.BlsFp6MulV.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (observations observations_append runDecoded linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked publicPath)
open Crypto.BlsFp12Conjugate.RISCV64 (source target copyLoop copy_iteration)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

abbrev SamePublic := Crypto.BlsFp2MulNr.RISCV64.SamePublic

private theorem empty (s t : CPU) : ∀ r ∈ ([] : List Reg) ++ [], s.reg r = t.reg r := by simp
private theorem stack_regs (s t : CPU) (sp : s.reg 2#5 = t.reg 2#5) :
    ∀ r ∈ ([2] : List Reg), s.reg r = t.reg r := by
  intro r h
  have eq : r = 2#5 := by simpa using h
  subst r
  exact sp

private theorem entry_public {s t : CPU} (same : SamePublic s t) : observations prepare s = observations prepare t := by
  have before := sized_phase_public wrapper_cert.1.2 (by decide +kernel) same.pc (empty s t)
  have pc : (runDecoded allocate s).pc = (runDecoded allocate t).pc := by
    rw [(allocate_effect s).1, (allocate_effect t).1, same.pc]
  have sp : (runDecoded allocate s).reg 2#5 = (runDecoded allocate t).reg 2#5 := by
    rw [(allocate_effect s).2, (allocate_effect t).2, temporary, temporary, same.sp]
  have saved := sized_phase_public wrapper_cert.2.1.2 (by decide +kernel) pc (stack_regs _ _ sp)
  rw [show prepare = allocate ++ saveAndPrepare by decide +kernel, observations_append, observations_append]
  exact congrArg₂ List.append before saved

private theorem word_public {u v : CPU} (pc : u.pc = v.pc)
    (src : u.reg 29#5 = v.reg 29#5) (dst : u.reg 30#5 = v.reg 30#5) :
    observations copyLoop u = observations copyLoop v := by
  have head := sized_phase_public (show sizedPhaseChecked 8 [29] [30] copyData = true by decide +kernel) (by decide +kernel) pc (by
    intro r h
    change r ∈ ([29,30] : List Reg) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact src
    · exact dst)
  have atBranch : (runDecoded copyData u).pc = (runDecoded copyData v).pc := by
    rw [linear_run_pc copyData u (by decide +kernel), linear_run_pc copyData v (by decide +kernel), pc]
  have tail := sized_phase_public (show sizedPhaseChecked 112 [] [] copyControl = true by decide +kernel) (by decide +kernel) atBranch (empty _ _)
  rw [copy_parts, observations_append, observations_append]
  exact congrArg₂ List.append head tail

private theorem loop_public {s t : CPU} (pc : s.pc = t.pc) (src : source s = source t) (dst : target s = target t)
    (count : s.reg 7#5 = t.reg 7#5) (n : Nat) :
    loopObservations s n = loopObservations t n ∧
    (runCopy s n).pc = (runCopy t n).pc ∧ source (runCopy s n) = source (runCopy t n) ∧
    target (runCopy s n) = target (runCopy t n) ∧ (runCopy s n).reg 7#5 = (runCopy t n).reg 7#5 := by
  induction n with
  | zero => exact ⟨rfl,pc,src,dst,count⟩
  | succ n ih =>
    obtain ⟨previous, pos, srcEq, dstEq, left⟩ := ih
    obtain ⟨_, srcS, dstS, countS, pcS, _, _, _⟩ := copy_iteration (runCopy s n)
    obtain ⟨_, srcT, dstT, countT, pcT, _, _, _⟩ := copy_iteration (runCopy t n)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [loopObservations, loopObservations, previous, word_public pos srcEq dstEq]
    · simp only [runCopy, pcS, pcT, pos, left]
    · simp only [runCopy, srcS, srcT, srcEq]
    · simp only [runCopy, dstS, dstT, dstEq]
    · simp only [runCopy, countS, countT, left]

private theorem phase_public (kind : Phase) {s t : CPU} (pc : s.pc = t.pc)
    (src : kind.source s = kind.source t) (dst : kind.target s = kind.target t) :
    kind.events s = kind.events t := by
  have a := setup_effect kind s
  have b := setup_effect kind t
  have shape : publicPath kind.setup = true := by cases kind <;> decide +kernel
  have pre := sized_phase_public (phase_cert kind).2.2.2 shape pc (empty _ _)
  have copy := loop_public (a.cursor.trans ((congrArg (· + BitVec.ofNat 64 kind.bytes) pc).trans b.cursor.symm))
    (a.source.trans (src.trans b.source.symm)) (a.target.trans (dst.trans b.target.symm))
    (a.count.trans b.count.symm) 12
  exact congrArg₂ List.append pre copy.1

private theorem callee_public {s t : CPU} (same : SamePublic s t) (a : Entered s) (b : Entered t) :
    Crypto.BlsFp2MulNr.RISCV64.SamePublic (child s) (child t) := by
  have temp : temporary s = temporary t := congrArg (· - 208#64) same.sp
  have left : input s = input t := same.left
  constructor
  · rw [child_pc s a, child_pc t b, calleeAddr, calleeAddr, same.pc]
  · rw [child_reg s 2#5 (by decide), child_reg t 2#5 (by decide), a.stack, b.stack, temp]
  · change (child s).reg 11#5 = (child t).reg 11#5
    rw [child_reg s 11#5 (by decide), child_reg t 11#5 (by decide)]
    exact a.source.trans ((congrArg (· + 192#64) left).trans b.source.symm)
  · change (child s).reg 10#5 = (child t).reg 10#5
    rw [child_reg s 10#5 (by decide), child_reg t 10#5 (by decide)]
    exact a.target.trans (temp.trans b.target.symm)
  · rw [child_link s a, child_link t b, same.pc]

private theorem tail_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations ((Crypto.Poly1305.RISCV64.callerLeave 96).map Crypto.AES128CTR.RISCV64.Op.core) s =
      observations ((Crypto.Poly1305.RISCV64.callerLeave 96).map Crypto.AES128CTR.RISCV64.Op.core) t := by
  have reads := sized_phase_public wrapper_cert.2.2.2.1.2 (by decide +kernel) pc (stack_regs _ _ sp)
  have retPC : (runDecoded restoreSlots s).pc = (runDecoded restoreSlots t).pc := by
    rw [linear_run_pc restoreSlots s (by decide +kernel), linear_run_pc restoreSlots t (by decide +kernel), pc]
  have ret := sized_phase_public wrapper_cert.2.2.2.2.2 (by decide +kernel) retPC (empty _ _)
  rw [show (Crypto.Poly1305.RISCV64.callerLeave 96).map Crypto.AES128CTR.RISCV64.Op.core = restoreSlots ++ finish
    by decide +kernel, observations_append, observations_append]
  exact congrArg₂ List.append reads ret

attribute [local irreducible] afterChild

theorem public_trace {s t : CPU} (bS : Boundary s) (bT : Boundary t) (same : SamePublic s t)
    (rs : Run s) (rt : Run t) : observation s = observation t := by
  have ps := entered_effect s
  have pt := entered_effect t
  have src : input s = input t := same.left
  have dst : output s = output t := same.output
  have temp : temporary s = temporary t := congrArg (· - 208#64) same.sp
  have branch := sized_phase_public (s := entered s) (t := entered t) wrapper_cert.2.2.1.2 (by decide +kernel)
    (by rw [ps.pc, pt.pc, same.pc]) (empty _ _)
  have inner := Crypto.BlsFp2MulNr.RISCV64.public_trace (nested_boundary s bS ps) (nested_boundary t bT pt)
    (callee_public same ps pt)
  have hpc : (afterChild s).pc = (afterChild t).pc := by rw [rs.child.returns, rt.child.returns, same.pc]
  have high := phase_public .high hpc
    (by simp only [Phase.source, rs.child.src, rt.child.src, src])
    (by simp only [Phase.target, rs.child.dst, rt.child.dst, dst])
  have mpc : (afterHigh s).pc = (afterHigh t).pc := by rw [rs.rotation.high.pc, rt.rotation.high.pc, hpc]
  have middle := phase_public .middle mpc
    (by simp only [Phase.source, rs.rotation.high.savedSrc, rt.rotation.high.savedSrc, rs.child.src, rt.child.src, src])
    (by simp only [Phase.target, rs.rotation.high.savedDst, rt.rotation.high.savedDst, rs.child.dst, rt.child.dst, dst])
  have lpc : (afterMiddle s).pc = (afterMiddle t).pc := by rw [rs.rotation.middle.pc, rt.rotation.middle.pc, mpc]
  have low := phase_public .low lpc
    (by simp only [Phase.source, rs.rotation.middle.stack, rt.rotation.middle.stack, rs.rotation.high.stack,
      rt.rotation.high.stack, rs.child.stack, rt.child.stack, temp])
    (by simp only [Phase.target, rs.rotation.middle.savedDst, rt.rotation.middle.savedDst, rs.rotation.high.savedDst,
      rt.rotation.high.savedDst, rs.child.dst, rt.child.dst, dst])
  have ending := tail_public (s := afterCopy s) (t := afterCopy t) (by rw [rs.rotation.cursor, rt.rotation.cursor, same.pc])
    (by rw [rs.rotation.stack, rt.rotation.stack, temp])
  simp only [observation, entry_public same, branch, inner, high, middle, low, ending]

end Crypto.BlsFp6MulV.RISCV64
