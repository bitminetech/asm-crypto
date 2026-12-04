import Proofs.KzgBitReversal.X86TraceData
import Proofs.KzgBitReversal.X86ReverseReplay

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

private theorem reverse_step_trace (n : Nat) (s : Cpu) (live : s.ms = none)
    (fits : n + 1 < 2 ^ 64) (count : s.regs.get .rcx = BitVec.ofNat 64 (n + 1))
    (resume : canonical s.rip = true) (finish : canonical (s.rip + 23#64) = true) :
    let out := execute reverseStep s
    (execute reverseGuard s).rip = s.rip + 5#64 ∧ (execute reverseGuard s).ms = none ∧
      out.rip = s.rip ∧ out.ms = none ∧ out.regs.get .rcx = BitVec.ofNat 64 n := by
  obtain ⟨subtract, positive, _⟩ := Crypto.KzgCellIndices.count_successor n fits
  have nonzero : s.regs.get .rcx ≠ 0#64 := fun zero => positive (count.symm.trans zero)
  let guard := execute reverseGuard s
  let prepared := execute reverseData guard
  obtain ⟨guardRegs, _, guardLive, guardPC⟩ := reverse_guard_effect s live finish
  have guardSite : guard.rip = s.rip + 5#64 := by rw [guardPC, if_neg nonzero] <;> rfl
  obtain ⟨_, _, counter, pc, _, ready, _⟩ := reverse_data guard guardLive
  have jump : prepared.rip + 2#64 + (-23#64) = s.rip := by
    rw [pc, guardSite]
    simp only [BitVec.add_assoc]
    change s.rip + (5#64 + (16#64 + (2#64 + (-23#64)))) = s.rip
    rw [show (5#64 + (16#64 + (2#64 + (-23#64)))) = 0#64 by decide +kernel, BitVec.add_zero]
  have state : execute reverseStep s = prepared.setRip s.rip := by
    rw [data_partition, execute_append, execute_append]
    exact reverse_back prepared s.rip ready jump resume
  dsimp only
  rw [state]
  refine ⟨guardSite, guardLive, rfl, ready, ?_⟩
  change prepared.regs.get .rcx = _
  rw [counter, guardRegs, count, subtract]

set_option maxRecDepth 8192 in
theorem reverse_trace (n : Nat) {s t : Cpu} (pc : s.rip = t.rip)
    (sLive : s.ms = none) (tLive : t.ms = none) (fits : n < 2 ^ 64)
    (sCount : s.regs.get .rcx = BitVec.ofNat 64 n)
    (tCount : t.regs.get .rcx = BitVec.ofNat 64 n)
    (resume : canonical s.rip = true) (finish : canonical (s.rip + 23#64) = true) :
    observations (reverseCode n) s = observations (reverseCode n) t := by
  induction n generalizing s t with
  | zero =>
    apply fragment_public reverse_guard_checked pc
    · exact (reverse_guard_effect s sLive finish).2.2.1
    · exact (reverse_guard_effect t tLive (by rwa [← pc])).2.2.1
    · rw [reverse_guard_data, reverse_guard_data]
  | succ n ih =>
    obtain ⟨sGuard, sGuardLive, sNext, sActive, sRest⟩ := reverse_step_trace n s sLive fits sCount resume finish
    obtain ⟨tGuard, tGuardLive, tNext, tActive, tRest⟩ :=
      reverse_step_trace n t tLive fits tCount (by rwa [← pc]) (by rwa [← pc])
    have first : observations reverseGuard s = observations reverseGuard t := by
      apply fragment_public reverse_guard_checked pc sGuardLive tGuardLive
      rw [reverse_guard_data, reverse_guard_data]
    have body : observations (reverseData ++ [reverseBack]) (execute reverseGuard s) =
        observations (reverseData ++ [reverseBack]) (execute reverseGuard t) := by
      apply fragment_public reverse_data_checked (by rw [sGuard, tGuard, pc])
      · rw [data_partition, List.append_assoc, execute_append] at sActive
        exact sActive
      · rw [data_partition, List.append_assoc, execute_append] at tActive
        exact tActive
      · rw [reverse_data_data, reverse_data_data]
    have stepTrace : observations reverseStep s = observations reverseStep t := by
      rw [data_partition, List.append_assoc, observations_append reverseGuard _ s, observations_append reverseGuard _ t, first, body]
    rw [reverseCode, observations_append, observations_append, stepTrace]
    exact congrArg (_ ++ ·) (ih (by rw [sNext, tNext, pc]) sActive tActive (by omega) sRest tRest
      (by rwa [sNext]) (by rwa [sNext]))

theorem exchange_trace (n : Nat) {s t : Cpu} (pc : s.rip = t.rip)
    (sLive : s.ms = none) (tLive : t.ms = none) (legal : canonical s.rip = true)
    (left : s.regs.get .rsi = t.regs.get .rsi) (right : s.regs.get .rdi = t.regs.get .rdi)
    (fits : 8 * n < 2 ^ 64) (sCount : s.regs.get .rcx = BitVec.ofNat 64 (8 * n))
    (tCount : t.regs.get .rcx = BitVec.ofNat 64 (8 * n)) :
    observations (exchangeCode n) s = observations (exchangeCode n) t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have sStep := exchange_effect s sLive legal
    have tStep := exchange_effect t tLive (by rwa [← pc])
    have count := sCount.trans tCount.symm
    have same := exchange_step_trace pc sLive tLive left right sStep.live tStep.live
    have nextPC : (execute exchange s).rip = (execute exchange t).rip := by
      rw [sStep.pc, tStep.pc, pc, count]
    have nextLeft : (execute exchange s).regs.get .rsi = (execute exchange t).regs.get .rsi := by
      rw [sStep.registers, tStep.registers]
      simp (config := {decide := true}) [Regs.get_set_ne, left]
    have nextRight : (execute exchange s).regs.get .rdi = (execute exchange t).regs.get .rdi := by
      rw [sStep.registers, tStep.registers]
      simp (config := {decide := true}) [Regs.get_set_ne, right]
    have countDown : BitVec.ofNat 64 (8 * (n + 1)) - 8#64 = BitVec.ofNat 64 (8 * n) := by
      rw [Nat.mul_succ, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have nextS : (execute exchange s).regs.get .rcx = BitVec.ofNat 64 (8 * n) := by
      rw [sStep.registers, Regs.get_set_same, sCount, countDown]
    have nextT : (execute exchange t).regs.get .rcx = BitVec.ofNat 64 (8 * n) := by
      rw [tStep.registers, Regs.get_set_same, tCount, countDown]
    rw [exchangeCode, observations_append, observations_append, same]
    by_cases last : s.regs.get .rcx = 8#64
    · have done : n = 0 := (last_exchange n fits).mp (sCount.symm.trans last)
      subst n
      rfl
    · have nextLegal : canonical (execute exchange s).rip = true := by
        rw [sStep.pc, if_neg last, BitVec.add_zero]
        exact legal
      exact congrArg (_ ++ ·) (ih nextPC sStep.live tStep.live nextLegal nextLeft nextRight (by omega) nextS nextT)

end Crypto.KzgBitReversal.X86_64
