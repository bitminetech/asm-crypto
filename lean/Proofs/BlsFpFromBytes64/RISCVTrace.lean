import Proofs.BlsFpFromBytes64.RISCVTail
import Proofs.BlsFpMul.RISCVStandardTrace
import Proofs.BlsFpAdd.RISCVStandardEntryPath

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (observations observations_length runDecoded linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked publicPath)

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  output : s.reg 11#5 = t.reg 11#5
  input : s.reg 10#5 = t.reg 10#5
  link : s.reg 1#5 = t.reg 1#5

theorem SamePublic.stack_region {s t : CPU} (pub : SamePublic s t) : Crypto.BlsFpFromBytes64.RISCV64.stack s = Crypto.BlsFpFromBytes64.RISCV64.stack t := by
  unfold Crypto.BlsFpFromBytes64.RISCV64.stack
  have sp : s.reg 2 = t.reg 2 := pub.stack
  rw [sp]

private theorem call_public (i : Stage) {s t : CPU} (pc : s.pc = t.pc) :
    observations (callCode i) s = observations (callCode i) t := by
  have shape : sizedPhaseChecked 0 [] [] (callCode i) = true := by cases i <;> decide +kernel
  have safe : publicPath (callCode i) = true := by cases i <;> decide +kernel
  exact sized_phase_public shape safe pc (by change ∀ r ∈ ([] : List Reg), _; simp)

private theorem equal_child_addresses {base : Addr} {start final s t : CPU} (pub : SamePublic start final)
    (i : Stage) (lhs : Pointers start s) (rhs : Pointers final t)
    (pcS : s.pc = base + BitVec.ofNat 64 i.setupOffset) (pcT : t.pc = base + BitVec.ofNat 64 i.setupOffset) :
    Crypto.BlsFpAdd.RISCV64.Standard.EntryPublic (entered i s) (entered i t) := by
  have x := entered_effect i base s pcS
  have y := entered_effect i base t pcT
  have sp : s.reg 2 = t.reg 2 := by
    have atStart : start.reg 2 = final.reg 2 := pub.stack
    rw [lhs.stack, rhs.stack, atStart]
  have dst : s.reg 9 = t.reg 9 := by
    have atStart : start.reg 11 = final.reg 11 := pub.output
    rw [lhs.destination, rhs.destination, atStart]
  refine ⟨x.code.trans y.code.symm, ?_, ?_, ?_, x.link.trans y.link.symm,
    x.stack.trans (sp.trans y.stack.symm)⟩
  · change (entered i s).reg 10 = (entered i t).reg 10
    rw [x.output, y.output]
    cases i <;> simp only [Stage.values, sp]
  · change (entered i s).reg 11 = (entered i t).reg 11
    rw [x.left, y.left]
    cases i <;> simp only [Stage.values, sp]
  · change (entered i s).reg 12 = (entered i t).reg 12
    rw [x.right, y.right]
    cases i <;> simp only [Stage.values, sp, dst]

private theorem multiplication_public (i : Stage) {s t : CPU} (pc : s.pc = t.pc)
    (child : Crypto.BlsFpAdd.RISCV64.Standard.EntryPublic (entered i s) (entered i t)) :
    multiplyTrace i s = multiplyTrace i t := by
  unfold multiplyTrace montgomeryCode
  rw [call_public i pc, observe_core, observe_core]
  apply congrArg (_ ++ ·)
  apply Crypto.BlsFpMul.RISCV64.StandardCall.public_trace
  refine ⟨child.pc, ?_⟩
  intro r member
  simp only [Crypto.BlsFpMul.RISCV64.StandardCall.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [rfl, child.link, child.stack, child.left, child.right, child.output]

private theorem exit_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations leaveCode s = observations leaveCode t := by
  have split : reloadCode ++ finishCode = leaveCode := List.take_append_drop 13 leaveCode
  have first := sized_phase_public
    (show sizedPhaseChecked 248 [2] [] reloadCode = true by decide +kernel)
    (by decide +kernel) pc (by
      intro r member
      change r ∈ ([2#5] : List Reg) at member
      have same : r = 2#5 := by simpa using member
      subst r
      exact sp)
  have next : (runDecoded reloadCode s).pc = (runDecoded reloadCode t).pc := by
    rw [linear_run_pc _ _ (by decide +kernel), linear_run_pc _ _ (by decide +kernel), pc]
  have last := sized_phase_public
    (show sizedPhaseChecked 0 [] [] finishCode = true by decide +kernel)
    (by decide +kernel) next (by change ∀ r ∈ ([] : List Reg), _; simp)
  rw [← split, Crypto.AES128CTR.RISCV64.observations_append, Crypto.AES128CTR.RISCV64.observations_append, first, last]

def trace (s : CPU) : List (List Access) := bodyTrace s ++ observations leaveCode (afterSum s)

def traceCount : Nat :=
  initialCode.length + ((callCode .low).length + montgomeryCode.length) +
    ((callCode .high).length + montgomeryCode.length) + (callCode .sum).length +
    addCode.length + leaveCode.length

theorem trace_count (s : CPU) : (trace s).length = traceCount := by
  simp only [trace, traceCount, bodyTrace, multiplyTrace,
    List.length_append, observations_length]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem public_trace {base : Addr} (a b : Invocation base) (pub : SamePublic a.cpu b.cpu) :
    trace a.cpu = trace b.cpu := by
  have head : observations initialCode a.cpu = observations initialCode b.cpu := by
    apply initial_public
    refine ⟨pub.pc, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact pub.stack
    · exact pub.input
  have factsA := (body_run a).2
  have factsB := (body_run b).2
  have initPC (c : Invocation base) : (initialized c.cpu).pc = base + BitVec.ofNat 64 Stage.low.setupOffset := by
    rw [(initialized_facts c).pc, c.pc]
    rfl
  have initPtr (c : Invocation base) : Pointers c.cpu (initialized c.cpu) :=
    ⟨(initialized_facts c).stack.trans (local_area_base c.cpu), (initialized_facts c).destination⟩
  have low := multiplication_public .low ((initPC a).trans (initPC b).symm)
    (equal_child_addresses pub .low (initPtr a) (initPtr b) (initPC a) (initPC b))
  have high := multiplication_public .high (factsA.lowPC.trans factsB.lowPC.symm)
    (equal_child_addresses pub .high factsA.lowPointers factsB.lowPointers factsA.lowPC factsB.lowPC)
  have lastCall := call_public .sum (factsA.highPC.trans factsB.highPC.symm)
  have sum := Crypto.BlsFpAdd.RISCV64.Standard.entry_public
    (equal_child_addresses pub .sum factsA.highPointers factsB.highPointers factsA.highPC factsB.highPC)
  have localSame : (localArea a.cpu).base = (localArea b.cpu).base := by
    unfold localArea
    rw [pub.stack_region]
  have finish := exit_public (factsA.pc.trans factsB.pc.symm) (factsA.stack.trans (localSame.trans factsB.stack.symm))
  simp only [trace, bodyTrace, head, low, high, lastCall, sum, finish]

end Crypto.BlsFpFromBytes64.RISCV64
