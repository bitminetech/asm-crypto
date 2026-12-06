import Proofs.AES128GCMAD.ARMGuard
import Reference.AES128GCMAD

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)

def capacityGuard (s : State) : State :=
  let reduced := runDecoded capacityCheck s
  if reduced.pc = s.pc + 8#64 then runDecoded outputCountCheck reduced else reduced

theorem capacity_guard_effect (s : State) :
    let out := capacityGuard s
    out.pc = (if (s.readReg64 .x9).toNat < 24 + (s.readReg64 .x24).toNat then
      s.pc + 0x13c#64 else s.pc + 16#64) ∧ out.mem = s.mem ∧ out.sp = s.sp ∧
      out.status = s.status ∧ out.readReg64 .x0 = s.readReg64 .x0 := by
  let reduced := runDecoded capacityCheck s
  have reduction : reduced.pc = (if (s.readReg64 .x9).toNat < 24 then
      s.pc + 0x13c#64 else s.pc + 8#64) ∧ reduced.mem = s.mem ∧
      reduced.sp = s.sp ∧ reduced.status = s.status ∧
      reduced.readReg64 .x9 = s.readReg64 .x9 - 24#64 := capacity_effect s
  obtain ⟨branch, memory, stack, status, capacity⟩ := reduction
  have count : reduced.readReg64 .x24 = s.readReg64 .x24 := capacity_check_keeps s .x24 (by decide)
  have code : reduced.readReg64 .x0 = s.readReg64 .x0 := capacity_check_keeps s .x0 (by decide)
  change let out := if reduced.pc = s.pc + 8#64 then runDecoded outputCountCheck reduced else reduced
    out.pc = _ ∧ out.mem = _ ∧ out.sp = _ ∧ out.status = _ ∧ out.readReg64 .x0 = _
  dsimp only
  by_cases belowHeader : (s.readReg64 .x9).toNat < 24
  · have insufficient : (s.readReg64 .x9).toNat < 24 + (s.readReg64 .x24).toNat := by omega
    have leaves : reduced.pc = s.pc + 0x13c#64 := by rw [branch, if_pos belowHeader]
    have branches : s.pc + 0x13c#64 ≠ s.pc + 8#64 :=
      fun h => (by decide : 0x13c#64 ≠ 8#64) ((BitVec.add_right_inj s.pc).mp h)
    rw [if_neg (fun same => branches (leaves.symm.trans same)), leaves, if_pos insufficient]
    exact ⟨rfl, memory, stack, status, code⟩
  · have advances : reduced.pc = s.pc + 8#64 := by rw [branch, if_neg belowHeader]
    have equivalent : (reduced.readReg64 .x9).toNat < (reduced.readReg64 .x24).toNat ↔
        (s.readReg64 .x9).toNat < 24 + (s.readReg64 .x24).toNat := by
      rw [capacity, count, BitVec.toNat_sub_of_le (Nat.le_of_not_gt belowHeader)]
      simp only [BitVec.reduceToNat]
      omega
    have checked : let out := runDecoded outputCountCheck reduced
        out.pc = (if (reduced.readReg64 .x9).toNat < (reduced.readReg64 .x24).toNat
          then reduced.pc + 0x134#64 else reduced.pc + 8#64) ∧
        out.mem = reduced.mem ∧ out.sp = reduced.sp ∧ out.status = reduced.status ∧
        out.readReg64 .x0 = reduced.readReg64 .x0 := output_count_effect reduced
    obtain ⟨next, nextMem, nextSP, nextStatus, nextCode⟩ := checked
    rw [if_pos advances]
    refine ⟨?_, nextMem.trans memory, nextSP.trans stack, nextStatus.trans status, nextCode.trans code⟩
    rw [next, advances]
    by_cases short : (s.readReg64 .x9).toNat < 24 + (s.readReg64 .x24).toNat
    · rw [if_pos (equivalent.mpr short), if_pos short]
      simp [BitVec.add_assoc]
    · rw [if_neg (fun h => short (equivalent.mp h)), if_neg short]
      simp [BitVec.add_assoc]

theorem output_header_guard_effect (s : State)
    (readable : s.mem.canRead (s.readReg64 .x23) 8 = true) :
    let out := capacityGuard (runDecoded outputHeader s)
    out.pc = (if (s.mem.read64 (s.readReg64 .x23)).toNat < 24 + (s.readReg64 .x24).toNat then
      s.pc + 0x144#64 else s.pc + 24#64) ∧ out.readReg64 .x0 = 1#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let loaded := runDecoded outputHeader s
  obtain ⟨code, capacity, count, stack, memory, pc, status⟩ := output_header_effect s readable
  obtain ⟨branch, nextMem, nextSP, nextStatus, nextCode⟩ := capacity_guard_effect loaded
  refine ⟨?_, nextCode.trans code, nextMem.trans memory, nextSP.trans stack, nextStatus.trans status⟩
  change loaded.readReg64 .x9 = _ at capacity
  rw [branch, capacity, count, pc]
  split <;> simp [BitVec.add_assoc]


def preAuthGuard (s : State) : State :=
  let lengthChecked := runDecoded inputLengthCheck (runDecoded inputHeader s)
  if lengthChecked.pc = s.pc + 36#64 then capacityGuard (runDecoded outputHeader lengthChecked)
  else lengthChecked

theorem pre_auth_guard_effect (s : State)
    (input : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true)
    (output : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    let count := (s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat
    let room := (s.mem.read64 (s.readReg64 .x4)).toNat
    let out := preAuthGuard s
    out.pc = (if count < 16 ∨ room < 24 + (count - 16) then s.pc + 0x168#64 else s.pc + 60#64) ∧
      out.readReg64 .x0 = (if count < 16 then 3#64 else 1#64) ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  dsimp only
  let seen := runDecoded inputHeader s
  let lengthChecked := runDecoded inputLengthCheck seen
  by_cases truncated : (s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat < 16
  · obtain ⟨leave, code, memory, stack, status⟩ := short_sealed_effect s input truncated
    change lengthChecked.pc = _ at leave
    have distinct : s.pc + 0x168#64 ≠ s.pc + 36#64 :=
      fun h => (by decide : 0x168#64 ≠ 36#64) ((BitVec.add_right_inj s.pc).mp h)
    change let out := if lengthChecked.pc = s.pc + 36#64 then
        capacityGuard (runDecoded outputHeader lengthChecked) else lengthChecked
      out.pc = _ ∧ out.readReg64 .x0 = _ ∧ out.mem = _ ∧ out.sp = _ ∧ out.status = _
    simp only [if_neg (fun h => distinct (leave.symm.trans h)), truncated, true_or, if_true]
    exact ⟨leave, code, memory, stack, status⟩
  · obtain ⟨_, _, _, _, dst, _, seenCount, seenSP, seenMem, seenPC, seenStatus⟩ :=
      input_header_effect s input
    obtain ⟨atLength, keptMem, keptSP, keptStatus, subtract⟩ := sealed_length_effect seen
    have phase : lengthChecked.pc = s.pc + 36#64 := by
      change lengthChecked.pc = _ at atLength
      rw [atLength, seenCount, if_neg truncated, seenPC]
      simp [BitVec.add_assoc]
    have data : lengthChecked.mem = s.mem := keptMem.trans seenMem
    have dest : lengthChecked.readReg64 .x23 = s.readReg64 .x4 :=
      (sealed_length_check_keeps seen .x23 (by decide)).trans dst
    have readable : lengthChecked.mem.canRead (lengthChecked.readReg64 .x23) 8 = true := by
      simpa only [data, dest] using output
    have count : (lengthChecked.readReg64 .x24).toNat =
        (s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat - 16 := by
      change lengthChecked.readReg64 .x24 = _ at subtract
      rw [subtract, seenCount, BitVec.toNat_sub_of_le (Nat.le_of_not_gt truncated)]
      rfl
    obtain ⟨guard, code, memory, stack, status⟩ := output_header_guard_effect lengthChecked readable
    change let out := if lengthChecked.pc = s.pc + 36#64 then
        capacityGuard (runDecoded outputHeader lengthChecked) else lengthChecked
      out.pc = _ ∧ out.readReg64 .x0 = _ ∧ out.mem = _ ∧ out.sp = _ ∧ out.status = _
    simp only [phase, if_true, truncated, false_or]
    refine ⟨?_, code, memory.trans data, stack.trans (keptSP.trans seenSP),
      status.trans (keptStatus.trans seenStatus)⟩
    rw [guard, dest, data, count, phase]
    split <;> simp [BitVec.add_assoc]

end Crypto.AES128GCMAD.ARM64
