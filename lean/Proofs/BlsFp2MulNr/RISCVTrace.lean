import Proofs.BlsFp2MulNr.RISCVPath

namespace Crypto.BlsFp2MulNr.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (observations observations_append runDecoded linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public)
open Crypto.BlsFp12Conjugate.RISCV64 (source target runCopy copyLoop)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2#5 = t.reg 2#5
  left : input s = input t
  output : output s = output t
  link : s.reg 1#5 = t.reg 1#5

private theorem empty (s t : CPU) : ∀ r ∈ ([] : List Reg) ++ [], s.reg r = t.reg r := by simp
private theorem stack_regs (s t : CPU) (sp : s.reg 2#5 = t.reg 2#5) :
    ∀ r ∈ ([2] : List Reg), s.reg r = t.reg r := by
  intro r h
  have eq : r = 2#5 := by simpa using h
  subst r
  exact sp

private theorem entry_public {s t : CPU} (same : SamePublic s t) : observations beforeSub s = observations beforeSub t := by
  have before := sized_phase_public access_checks.1 (by decide +kernel) same.pc (empty s t)
  have pc : (runDecoded allocate s).pc = (runDecoded allocate t).pc := by
    rw [(allocated_registers s).1, (allocated_registers t).1, same.pc]
  have sp : (runDecoded allocate s).reg 2#5 = (runDecoded allocate t).reg 2#5 := by
    rw [(allocated_registers s).2, (allocated_registers t).2, temporary, temporary, same.sp]
  have saved := sized_phase_public access_checks.2.1 (by decide +kernel) pc (stack_regs _ _ sp)
  rw [show beforeSub = allocate ++ spills by decide +kernel, observations_append, observations_append]
  exact congrArg₂ List.append before saved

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
  have tail := sized_phase_public copy_checks.2.2.2 (by decide +kernel) atBranch (empty _ _)
  rw [copy_parts, observations_append, observations_append]
  exact congrArg₂ List.append head tail

attribute [local irreducible] atCopy runCopy

private theorem copies_public {s t : CPU} (a : Boundary s) (b : Boundary t) (same : SamePublic s t)
    (p : CopyReady s) (q : CopyReady t) (n : Nat) (fits : n ≤ 6) :
    loopObservations (atCopy s) n = loopObservations (atCopy t) n := by
  induction n with
  | zero => simp only [loopObservations]
  | succ n ih =>
    have u := iteration s a p n (by omega)
    have v := iteration t b q n (by omega)
    have pc : (runCopy (atCopy s) n).pc = (runCopy (atCopy t) n).pc := by
      rw [u.pc, v.pc, p.cursor, q.cursor, same.pc]
    have src : source (runCopy (atCopy s) n) = source (runCopy (atCopy t) n) := by
      rw [u.src, v.src, p.source, q.source]
      exact congrArg (· + BitVec.ofNat 64 (8*n)) (congrArg (· - 160#64) same.sp)
    have dst : target (runCopy (atCopy s) n) = target (runCopy (atCopy t) n) := by
      rw [u.dst, v.dst, p.target, q.target]
      exact congrArg (· + BitVec.ofNat 64 (8*n)) same.output
    simp only [loopObservations]
    exact congrArg₂ List.append (ih (by omega)) (word_public pc src dst)

private theorem sub_public {s t : CPU} (same : SamePublic s t) :
    Crypto.BlsFpSub.RISCV64.SamePublic (subEntry s) (subEntry t) := by
  have p : Prepared s (subArgs s) := prepared s
  have q : Prepared t (subArgs t) := prepared t
  have frame : temporary s = temporary t := congrArg (· - 160#64) same.sp
  have before : (subArgs s).pc = (subArgs t).pc := by rw [p.pc, q.pc, same.pc]
  constructor
  · change (CallSite.difference.op.step (subArgs s)).pc = (CallSite.difference.op.step (subArgs t)).pc
    rw [call_pc .difference _ _ p.pc, call_pc .difference _ _ q.pc, same.pc]
  · exact (call_register .difference _ _ (by decide)).trans (p.left.trans
      (same.left.trans ((call_register .difference _ _ (by decide)).trans q.left).symm))
  · exact (call_register .difference _ _ (by decide)).trans (p.right.trans
      ((congrArg (· + 48#64) same.left).trans ((call_register .difference _ _ (by decide)).trans q.right).symm))
  · exact (call_register .difference _ _ (by decide)).trans (p.target.trans
      (frame.trans ((call_register .difference _ _ (by decide)).trans q.target).symm))
  · change (CallSite.difference.op.step (subArgs s)).reg 1#5 = (CallSite.difference.op.step (subArgs t)).reg 1#5
    rw [call_link, call_link, before]
  · exact (call_register .difference _ _ (by decide)).trans (p.stack.trans
      (frame.trans ((call_register .difference _ _ (by decide)).trans q.stack).symm))

private theorem add_public {s t : CPU} (same : SamePublic s t) (ps : Subtracted s) (pt : Subtracted t) :
    Crypto.BlsFpAdd.RISCV64.SamePublic (addEntry s) (addEntry t) := by
  have p : SumArgs (afterSub s) (addArgs s) := sum_args _
  have q : SumArgs (afterSub t) (addArgs t) := sum_args _
  have frame : temporary s = temporary t := congrArg (· - 160#64) same.sp
  have atS : (addArgs s).pc = s.pc + 54#64 := by rw [p.pc, ps.pc, BitVec.add_assoc]; rfl
  have atT : (addArgs t).pc = t.pc + 54#64 := by rw [q.pc, pt.pc, BitVec.add_assoc]; rfl
  have args : (addArgs s).pc = (addArgs t).pc := by rw [atS, atT, same.pc]
  have src : (afterSub s).reg 18#5 = (afterSub t).reg 18#5 := by rw [ps.savedSrc, pt.savedSrc, same.left]
  have dst : (afterSub s).reg 9#5 = (afterSub t).reg 9#5 := by rw [ps.savedDst, pt.savedDst, same.output]
  constructor
  · change (CallSite.sum.op.step (addArgs s)).pc = (CallSite.sum.op.step (addArgs t)).pc
    rw [call_pc .sum _ _ atS, call_pc .sum _ _ atT, same.pc]
  · exact (call_register .sum _ _ (by decide)).trans (p.left.trans
      (src.trans ((call_register .sum _ _ (by decide)).trans q.left).symm))
  · exact (call_register .sum _ _ (by decide)).trans (p.right.trans
      ((congrArg (· + 48#64) src).trans ((call_register .sum _ _ (by decide)).trans q.right).symm))
  · exact (call_register .sum _ _ (by decide)).trans (p.target.trans
      ((congrArg (· + 48#64) dst).trans ((call_register .sum _ _ (by decide)).trans q.target).symm))
  · change (CallSite.sum.op.step (addArgs s)).reg 1#5 = (CallSite.sum.op.step (addArgs t)).reg 1#5
    rw [call_link, call_link, args]
  · exact (call_register .sum _ _ (by decide)).trans (p.stack.trans (ps.stack.trans
      (frame.trans (((call_register .sum _ _ (by decide)).trans q.stack).trans pt.stack).symm)))

private theorem tail_public {u v : CPU} (pc : u.pc = v.pc) (sp : u.reg 2#5 = v.reg 2#5) :
    observations tailCode u = observations tailCode v := by
  have reads := sized_phase_public access_checks.2.2.2.2.2.2.1 (by decide +kernel) pc (stack_regs _ _ sp)
  have retPC : (runDecoded loads u).pc = (runDecoded loads v).pc := by
    rw [linear_run_pc loads u (by decide +kernel), linear_run_pc loads v (by decide +kernel), pc]
  have ret := sized_phase_public access_checks.2.2.2.2.2.2.2 (by decide +kernel) retPC (empty _ _)
  rw [show tailCode = loads ++ finish by decide +kernel, observations_append, observations_append]
  exact congrArg₂ List.append reads ret

set_option maxHeartbeats 6500000 in
theorem public_trace {s t : CPU} (bs : Boundary s) (bt : Boundary t) (same : SamePublic s t) :
    observation s = observation t := by
  have ps : Prepared s (subArgs s) := prepared s
  have pt : Prepared t (subArgs t) := prepared t
  have fs := subtract_effect s bs
  have ft := subtract_effect t bt
  have gs := add_effect s bs fs
  have gt := add_effect t bt ft
  have cs := ready_copy s gs
  have ct := ready_copy t gt
  have ws := copy_effect s bs cs
  have wt := copy_effect t bt ct
  have subPC : (subArgs s).pc = (subArgs t).pc := by rw [ps.pc, pt.pc, same.pc]
  have subRet : (afterSub s).pc = (afterSub t).pc := by rw [fs.pc, ft.pc, same.pc]
  have argsS : SumArgs (afterSub s) (addArgs s) := sum_args _
  have argsT : SumArgs (afterSub t) (addArgs t) := sum_args _
  have addPC : (addArgs s).pc = (addArgs t).pc := by rw [argsS.pc, argsT.pc, subRet]
  have addRet : (afterAdd s).pc = (afterAdd t).pc := by rw [gs.pc, gt.pc, same.pc]
  have returnPC : (afterCopy s).pc = (afterCopy t).pc := by rw [ws.cursor, wt.cursor, same.pc]
  have returnSP : (afterCopy s).reg 2#5 = (afterCopy t).reg 2#5 := by rw [ws.stack, wt.stack, temporary, temporary, same.sp]
  have jump₁ := sized_phase_public access_checks.2.2.1 (by decide +kernel) subPC (empty _ _)
  have sub := Crypto.BlsFpSub.RISCV64.public_trace (sub_public same)
  have args := sized_phase_public access_checks.2.2.2.1 (by decide +kernel) subRet (empty _ _)
  have jump₂ := sized_phase_public access_checks.2.2.2.2.1 (by decide +kernel) addPC (empty _ _)
  have add := Crypto.BlsFpAdd.RISCV64.public_trace (add_public same fs ft)
  have copy := sized_phase_public access_checks.2.2.2.2.2.1 (by decide +kernel) addRet (empty _ _)
  simp only [observation, entry_public same, jump₁, sub, args, jump₂, add, copy,
    copies_public bs bt same cs ct 6 (by decide), tail_public returnPC returnSP]

end Crypto.BlsFp2MulNr.RISCV64
