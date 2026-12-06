import Proofs.AES128GCMAD.ARMCapacity

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)

structure ReadyForAuth (s out : State) : Prop where
  key : out.readReg64 .x19 = s.readReg64 .x0
  iv : out.readReg64 .x20 = s.readReg64 .x1
  sealed : out.readReg64 .x21 = s.readReg64 .x2
  aad : out.readReg64 .x22 = s.readReg64 .x3
  output : out.readReg64 .x23 = s.readReg64 .x4
  count : out.readReg64 .x24 = s.mem.read64 (s.readReg64 .x2 + 16#64) - 16#64
  pc : out.pc = s.pc + 60#64
  stack : out.sp = s.sp
  memory : out.mem = s.mem
  status : out.status = s.status

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem ready_for_auth (s : State)
    (input : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true)
    (output : s.mem.canRead (s.readReg64 .x4) 8 = true)
    (hasTag : 16 ≤ (s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat)
    (enough : 24 + ((s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat - 16) ≤ (s.mem.read64 (s.readReg64 .x4)).toNat) :
    ReadyForAuth s (preAuthGuard s) := by
  let header := runDecoded inputHeader s
  let counted := runDecoded inputLengthCheck header
  let outputHeaderState := runDecoded outputHeader counted
  let capacityChecked := runDecoded capacityCheck outputHeaderState
  let finished := runDecoded outputCountCheck capacityChecked
  obtain ⟨key, iv, sealed, aad, dest, _, count, _, headerMemory, headerPC, _⟩ := input_header_effect s input
  obtain ⟨lengthPC, lengthMemory, _, _, countValue⟩ := sealed_length_effect header
  have nextPC : counted.pc = s.pc + 36#64 := by
    change counted.pc = _ at lengthPC
    rw [lengthPC, count, if_neg (Nat.not_lt.mpr hasTag), headerPC]
    simp [BitVec.add_assoc]
  have destReg : counted.readReg64 .x23 = s.readReg64 .x4 :=
    (sealed_length_check_keeps header .x23 (by decide)).trans dest
  have readCapacity : counted.mem.canRead (counted.readReg64 .x23) 8 = true := by
    change counted.mem = header.mem at lengthMemory
    rw [lengthMemory, headerMemory, destReg]
    exact output
  obtain ⟨_, capacity, _, _, _, _, _⟩ := output_header_effect counted readCapacity
  have headerRoom : ¬(outputHeaderState.readReg64 .x9).toNat < 24 := by
    change outputHeaderState.readReg64 .x9 = _ at capacity
    change counted.mem = header.mem at lengthMemory
    rw [capacity, lengthMemory, headerMemory, destReg]
    omega
  have nextCount : capacityChecked.pc = outputHeaderState.pc + 8#64 := by
    rw [(capacity_effect outputHeaderState).1, if_neg headerRoom]
  have shape : preAuthGuard s = finished := by
    unfold preAuthGuard capacityGuard
    change (if counted.pc = s.pc + 36#64 then
      if capacityChecked.pc = outputHeaderState.pc + 8#64 then finished else capacityChecked else counted) = finished
    rw [if_pos nextPC, if_pos nextCount]
  have kept (r : Reg) (statusReg : r ≠ .x0) (capacityReg : r ≠ .x9) (countReg : r ≠ .x24) :
      finished.readReg64 r = header.readReg64 r := by
    exact (output_count_check_keeps capacityChecked r).trans ((capacity_check_keeps outputHeaderState r capacityReg).trans
      ((output_header_keeps counted r statusReg capacityReg readCapacity).trans (sealed_length_check_keeps header r countReg)))
  have payload : finished.readReg64 .x24 = s.mem.read64 (s.readReg64 .x2 + 16#64) - 16#64 := by
    refine (output_count_check_keeps capacityChecked _).trans ((capacity_check_keeps outputHeaderState _ (by decide)).trans
      ((output_header_keeps counted _ (by decide) (by decide) readCapacity).trans ?_))
    exact countValue.trans (congrArg (· - 16#64) count)
  obtain ⟨pc, _, memory, stack, status⟩ := pre_auth_guard_effect s input output
  have success : ¬((s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat < 16 ∨
      (s.mem.read64 (s.readReg64 .x4)).toNat < 24 + ((s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat - 16)) := by omega
  rw [shape]
  refine ⟨(kept _ (by decide) (by decide) (by decide)).trans key,
    (kept _ (by decide) (by decide) (by decide)).trans iv,
    (kept _ (by decide) (by decide) (by decide)).trans sealed,
    (kept _ (by decide) (by decide) (by decide)).trans aad,
    (kept _ (by decide) (by decide) (by decide)).trans dest,
    payload, ?_, ?_, ?_, ?_⟩
  · simpa only [shape, if_neg success] using pc
  · simpa only [shape] using stack
  · simpa only [shape] using memory
  · simpa only [shape] using status

end Crypto.AES128GCMAD.ARM64
