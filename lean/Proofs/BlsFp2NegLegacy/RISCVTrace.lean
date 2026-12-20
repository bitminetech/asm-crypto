import Proofs.BlsFp2NegLegacy.RISCVRun

namespace Crypto.BlsFp2NegLegacy.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (observations observations_append runDecoded linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public)
open Crypto.BlsFp12Conjugate.RISCV64 (source target runCopy copyLoop)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

open Crypto.BlsFp2MulNr.RISCV64 (input output temporary)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (callerLeave)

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

private theorem entry_public {s t : CPU} (same : SamePublic s t) : observations enter s = observations enter t := by
  have before := sized_phase_public access_checks.1 (by decide +kernel) same.pc (empty s t)
  have pc : (runDecoded allocate s).pc = (runDecoded allocate t).pc := by
    rw [(allocated_registers s).1, (allocated_registers t).1, same.pc]
  have sp : (runDecoded allocate s).reg 2#5 = (runDecoded allocate t).reg 2#5 := by
    rw [(allocated_registers s).2, (allocated_registers t).2, temporary, temporary, same.sp]
  have saved := sized_phase_public access_checks.2.1 (by decide +kernel) pc (stack_regs _ _ sp)
  rw [show enter = allocate ++ spills by decide +kernel, observations_append, observations_append]
  exact congrArg₂ List.append before saved

private theorem word_public {u v : CPU} (pc : u.pc = v.pc)
    (src : u.reg 29#5 = v.reg 29#5) (dst : u.reg 30#5 = v.reg 30#5) :
    observations copyLoop u = observations copyLoop v := by
  have head := sized_phase_public (copy_checks false).2.2.1 (by decide +kernel) pc (by
    intro r h
    change r ∈ ([29,30] : List Reg) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact src
    · exact dst)
  have atBranch : (runDecoded copyData u).pc = (runDecoded copyData v).pc := by
    rw [linear_run_pc copyData u (by decide +kernel), linear_run_pc copyData v (by decide +kernel), pc]
  have tail := sized_phase_public (copy_checks false).2.2.2 (by decide +kernel) atBranch (empty _ _)
  rw [copy_parts, observations_append, observations_append]
  exact congrArg₂ List.append head tail

attribute [local irreducible] atCopy runCopy

private theorem copies_public {s t u v : CPU} {high : Bool} (same : SamePublic s t)
    (p : CopyReady s high u) (q : CopyReady t high v) (n : Nat) (fits : n ≤ 6) :
    loopObservations u n = loopObservations v n := by
  induction n with
  | zero => simp only [loopObservations]
  | succ n ih =>
    have a := iteration p n (by omega)
    have b := iteration q n (by omega)
    have pc : (runCopy u n).pc = (runCopy v n).pc := by
      rw [a.pc, b.pc, p.cursor, q.cursor, same.pc]
    have src : source (runCopy u n) = source (runCopy v n) := by
      rw [a.src, b.src, p.source, q.source, same.left]
    have dst : target (runCopy u n) = target (runCopy v n) := by
      rw [a.dst, b.dst, p.target, q.target, temporary, temporary, same.sp]
    simp only [loopObservations]
    exact congrArg₂ List.append (ih (by omega)) (word_public pc src dst)

private theorem phase_public {s t u v : CPU} {high : Bool} (same : SamePublic s t)
    (p : Ready s high u) (q : Ready t high v) : phaseEvents high u = phaseEvents high v := by
  obtain ⟨_, a⟩ := p.args
  obtain ⟨_, b⟩ := q.args
  have pc : u.pc = v.pc := by rw [a.pc, b.pc, same.pc]
  have temp : temporary s = temporary t := congrArg (· - 160#64) same.sp
  have left := copy_ready p
  have right := copy_ready q
  have pc' : (runCopy (atCopy high u) 6).pc = (runCopy (atCopy high v) 6).pc := by
    rw [(iteration left 6 (by decide)).pc, (iteration right 6 (by decide)).pc,
      left.cursor, right.cursor, same.pc]
  obtain ⟨_, _, _, setup, args, jump⟩ := phase_checks high
  have start := sized_phase_public setup (by cases high <;> decide +kernel) pc (empty _ _)
  have copied := copies_public same left right 6 (by decide)
  have ready := sized_phase_public args (by cases high <;> decide +kernel) pc' (empty _ _)
  obtain ⟨pa, ia, oa, sa, la, ca⟩ := invoke_state p
  obtain ⟨pb, ib, ob, sb, lb, cb⟩ := invoke_state q
  have cursor : (prepared high u).pc = (prepared high v).pc := by rw [ca, cb, same.pc]
  have callObs := sized_phase_public jump (by cases high <;> decide +kernel) cursor (empty _ _)
  have leaf := Crypto.BlsFpNeg.RISCV64.Standard.Actual.entry_public
    (s := invoke high u) (t := invoke high v)
    ⟨by rw [pa, pb, same.pc], by rw [ia, ib, temp], by rw [oa, ob, same.output],
      by rw [la, lb, same.pc], by rw [sa, sb, temp]⟩
  unfold phaseEvents
  rw [start, copied, ready, callObs, leaf]

def tailCode := (callerLeave 48).map Op.core

private theorem tail_public {u v : CPU} (pc : u.pc = v.pc) (sp : u.reg 2#5 = v.reg 2#5) :
    observations tailCode u = observations tailCode v := by
  have reads := sized_phase_public access_checks.2.2.1 (by decide +kernel) pc (stack_regs _ _ sp)
  have retPC : (runDecoded loads u).pc = (runDecoded loads v).pc := by
    rw [linear_run_pc loads u (by decide +kernel), linear_run_pc loads v (by decide +kernel), pc]
  have ret := sized_phase_public access_checks.2.2.2 (by decide +kernel) retPC (empty _ _)
  rw [show tailCode = loads ++ finish by decide +kernel, observations_append, observations_append]
  exact congrArg₂ List.append reads ret

set_option maxHeartbeats 6500000 in
theorem public_trace {s t : CPU} (bs : Boundary s) (bt : Boundary t) (same : SamePublic s t) :
    observation s = observation t := by
  obtain ⟨low, high, atTail⟩ := stages s bs
  obtain ⟨low', high', atTail'⟩ := stages t bt
  have pc : (finished s).pc = (finished t).pc := by rw [atTail, atTail', same.pc]
  have sp : (finished s).reg 2#5 = (finished t).reg 2#5 := by
    rw [(body s bs).stack, (body t bt).stack, temporary, temporary, same.sp]
  have tail := tail_public pc sp
  unfold tailCode at tail
  unfold observation
  rw [entry_public same, phase_public same low low', phase_public same high high', tail]

end Crypto.BlsFp2NegLegacy.RISCV64
