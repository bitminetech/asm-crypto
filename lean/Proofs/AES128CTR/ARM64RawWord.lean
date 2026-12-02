import Proofs.AES128CTR.ARM64ExpandPrefix
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)

def readExpansionWord (s : Arm64.State) : Arm64.State :=
  runDecoded expansionSelectCode (runDecoded expansionPreviousCode s)

def writeExpansionWord (s : Arm64.State) : Arm64.State :=
  runDecoded expandWordControl (runDecoded appendWordCode s)

def expandOrdinaryWord (s : Arm64.State) : Arm64.State := writeExpansionWord (readExpansionWord s)

private def expandSaved (r : Nat) : Bool := decide (r = 20 ∨ r = 22)

set_option maxRecDepth 4096 in
theorem write_expansion_word_effect (s : Arm64.State) (i : Fin 44)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (back : s.mem.canRead (expansionWordAddress s - 16#64) 4 = true)
    (write : s.mem.canWrite (expansionWordAddress s) 4 = true) :
    let out := writeExpansionWord s
    out.mem = s.mem.write32 (expansionWordAddress s)
      (s.readReg32 .x23 ^^^ s.mem.read32 (expansionWordAddress s - 16#64)) ∧
    out.readReg64 .x21 = BitVec.ofNat 64 (i.val + 1) ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
    out.readReg64 .x22 = s.readReg64 .x22 ∧ out.sp = s.sp ∧ out.status = s.status ∧
    out.pc = (if i.val < 43 then s.pc - 84#64 else s.pc + 28#64) := by
  let stored := runDecoded appendWordCode s
  obtain ⟨mem, old, rcon, schedule, sp, live, pc⟩ := append_word_effect s back write
  obtain ⟨next, kept, finalSP, finalLive, finalPC⟩ := expand_word_control_effect stored i (old.trans index)
  have frame := decoded_register_frame expandSaved expandWordControl stored (by decide +kernel)
  refine ⟨kept.trans mem, next, (frame.regs 20 (by decide)).trans schedule,
    (frame.regs 22 (by decide)).trans rcon, finalSP.trans sp, finalLive.trans live, ?_⟩
  change (runDecoded expandWordControl stored).pc = _
  rw [finalPC, pc]
  by_cases more : i.val < 43 <;> simp [more, BitVec.sub_eq_add_neg, BitVec.add_assoc]

set_option maxRecDepth 4096 in
theorem read_expansion_word_effect (s : Arm64.State) (i : Fin 44)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (read : s.mem.canRead (expansionWordAddress s - 4#64) 4 = true) :
    let out := readExpansionWord s
    out.readReg32 .x23 = s.mem.read32 (expansionWordAddress s - 4#64) ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = s.pc + (if i.val % 4 = 0 then 16#64 else 84#64) := by
  let loaded := runDecoded expansionPreviousCode s
  let selected := readExpansionWord s
  obtain ⟨value, position, rcon, key, mem, sp, live, pc⟩ := expansion_previous_effect s read
  obtain ⟨jump, regs, kept, stack, status⟩ := expansion_select_effect loaded i (position.trans index)
  change selected.regs = loaded.regs at regs
  have same (r : BitVec 5) : selected.readReg64 (.gpr r) = loaded.readReg64 (.gpr r) := by
    simp only [Arm64.State.readReg64, regs]
  have sameWord : selected.readReg32 .x23 = loaded.readReg32 .x23 := by
    exact congrArg (BitVec.truncate 32) (same 23)
  refine ⟨sameWord.trans value, (same 21).trans position, (same 22).trans rcon, (same 20).trans key, kept.trans mem,
    stack.trans sp, status.trans live, ?_⟩
  change (runDecoded expansionSelectCode loaded).pc = _
  rw [jump, pc]
  by_cases rotate : i.val % 4 = 0 <;> simp [rotate, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem ordinary_expansion_word_effect (s : Arm64.State) (i : Fin 44)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (ordinary : i.val % 4 ≠ 0)
    (previous : s.mem.canRead (expansionWordAddress s - 4#64) 4 = true)
    (back : s.mem.canRead (expansionWordAddress s - 16#64) 4 = true)
    (write : s.mem.canWrite (expansionWordAddress s) 4 = true) :
    let out := expandOrdinaryWord s
    let value := scheduleWord i.val (s.mem.read32 (expansionWordAddress s - 4#64))
      (s.mem.read32 (expansionWordAddress s - 16#64)) 0
    out.mem = s.mem.write32 (expansionWordAddress s) value ∧
    out.readReg64 .x21 = BitVec.ofNat 64 (i.val + 1) ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
    out.readReg64 .x22 = s.readReg64 .x22 ∧ out.sp = s.sp ∧ out.status = s.status ∧
    out.pc = (if i.val < 43 then s.pc else s.pc + 112#64) := by
  let ready := readExpansionWord s
  obtain ⟨word, cursor, rcon, schedule, priorMem, priorSP, priorLive, priorPC⟩ := read_expansion_word_effect s i index previous
  have address : expansionWordAddress ready = expansionWordAddress s := by
    unfold expansionWordAddress
    rw [priorSP, cursor]
  obtain ⟨mem, next, key, constant, sp, live, branch⟩ := write_expansion_word_effect ready i (cursor.trans index)
    (by rw [address, priorMem]; exact back) (by rw [address, priorMem]; exact write)
  refine ⟨?_, next, key.trans schedule, constant.trans rcon, sp.trans priorSP, live.trans priorLive, ?_⟩
  · change (writeExpansionWord ready).mem = _
    rw [mem, address, word, priorMem, scheduleWord, if_neg ordinary, BitVec.xor_comm]
  · change (writeExpansionWord ready).pc = _
    rw [branch, priorPC, if_neg ordinary]
    by_cases more : i.val < 43 <;> simp [more, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
