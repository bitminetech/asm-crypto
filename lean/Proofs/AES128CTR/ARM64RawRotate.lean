import Proofs.AES128CTR.ARM64ExpandRotate
import Proofs.AES128CTR.ARM64RawWord
import Proofs.ARM64.ImportedCellFrame

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded read32_of_cells read32_write32 write32_cells_outside)

def expansionConstant (i : Nat) : UInt8 := Nat.repeat EthLib.Cryptography.Aes.xtimes (i / 4 - 1) 1

def injectExpansionConstant (s : Arm64.State) : Arm64.State :=
  runDecoded roundConstantCode (rotateSubWord (readExpansionWord s))

def expandRotatingWord (s : Arm64.State) : Arm64.State := writeExpansionWord (injectExpansionConstant s)

structure RotatingExpansionAccess (s : Arm64.State) (i : Fin 44) : Prop where
  previous : s.mem.canRead (expansionWordAddress s - 4#64) 4 = true
  staging : RotateWordAccess (readExpansionWord s)
  calls : SubWordAccess (rotateSubWordEntry (readExpansionWord s))
  aligned : (rotateSubWord (readExpansionWord s)).spAligned = true
  substitution : (rotateSubWord (readExpansionWord s)).mem.canRead (subWordBuffer (rotateSubWord (readExpansionWord s))) 4 = true
  constant : (rotateSubWord (readExpansionWord s)).mem.canRead ((rotateSubWord (readExpansionWord s)).readReg64 .x22) 1 = true
  literal : (rotateSubWord (readExpansionWord s)).mem.read8 ((rotateSubWord (readExpansionWord s)).readReg64 .x22) =
    (expansionConstant i.val).toBitVec
  back : (injectExpansionConstant s).mem.canRead (expansionWordAddress s - 16#64) 4 = true
  write : (injectExpansionConstant s).mem.canWrite (expansionWordAddress s) 4 = true
  separated : ∀ byte : Fin 4, OutsideExpandSubWord s (expansionWordAddress s - 16#64 + BitVec.ofNat 64 byte.val)

attribute [local irreducible] rotateSubWord writeExpansionWord readExpansionWord

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem rotating_expansion_word_effect (s : Arm64.State) (i : Fin 44)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (rotates : i.val % 4 = 0)
    (access : RotatingExpansionAccess s i) :
    let out := expandRotatingWord s
    let value := scheduleWord i.val (s.mem.read32 (expansionWordAddress s - 4#64))
      (s.mem.read32 (expansionWordAddress s - 16#64)) (expansionConstant i.val)
    out.mem.read32 (expansionWordAddress s) = value ∧
    out.readReg64 .x21 = BitVec.ofNat 64 (i.val + 1) ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
    out.readReg64 .x22 = s.readReg64 .x22 + 1#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc ∧
    (∀ p, OutsideExpandSubWord s p → 4 ≤ (p - expansionWordAddress s).toNat → out.mem.cells p = s.mem.cells p) := by
  let ready := readExpansionWord s
  let rotated := rotateSubWord ready
  let prepared := injectExpansionConstant s
  obtain ⟨word, indexReady, pointer, schedule, readyMem, readySP, readyLive, readyPC⟩ :=
    read_expansion_word_effect s i index access.previous
  obtain ⟨subbed, rotateSP, rotateLive, rotatePC, regs, cells⟩ := rotate_subword_effect ready access.staging access.calls
  obtain ⟨mixed, nextConstant, count, base, mixedMem, mixedSP, mixedLive, mixedPC⟩ :=
    round_constant_effect rotated access.aligned access.substitution access.constant
  have cursor : prepared.readReg64 .x21 = s.readReg64 .x21 := count.trans ((regs 21 (by decide)).trans indexReady)
  have stack : prepared.sp = s.sp := mixedSP.trans (rotateSP.trans readySP)
  have address : expansionWordAddress prepared = expansionWordAddress s := by
    unfold expansionWordAddress
    rw [stack, cursor]
  obtain ⟨mem, next, output, constant, sp, live, branch⟩ :=
    write_expansion_word_effect prepared i (cursor.trans index)
      (by rw [address]; exact access.back) (by rw [address]; exact access.write)
  have kept (p : BitVec 64) (outside : OutsideExpandSubWord s p) : prepared.mem.cells p = s.mem.cells p := by
    have window : subWordBuffer ready = subWordBuffer s := congrArg (· + 176#64) readySP
    have scratch : sboxStack ready = sboxStack s := congrArg (· - 288#64) readySP
    have away : OutsideExpandSubWord ready p := by
      refine ⟨?_, ?_, ?_⟩
      · rw [window]; exact outside.window
      · rw [scratch]; exact outside.scratch
      · rw [scratch]; exact outside.saved
    exact (congrArg (fun m : Arm64.Memory => m.cells p) mixedMem).trans
      ((cells p away).trans (congrArg (fun m : Arm64.Memory => m.cells p) readyMem))
  refine ⟨?_, next, output.trans (base.trans ((regs 20 (by decide)).trans schedule)), ?_,
    sp.trans stack, live.trans (mixedLive.trans (rotateLive.trans readyLive)), ?_, ?_⟩
  · change (writeExpansionWord prepared).mem.read32 (expansionWordAddress s) = _
    have reduced : prepared.readReg32 .x23 =
        subWord32 ((s.mem.read32 (expansionWordAddress s - 4#64)).rotateRight 8) ^^^
          (expansionConstant i.val).toBitVec.zeroExtend 32 := by
      have rotatedWord : rotated.mem.read32 (rotated.sp + 176#64) = _ := subbed
      change prepared.readReg32 .x23 = _ at mixed
      change ready.readReg32 .x23 = _ at word
      rw [mixed, rotatedWord, word, access.literal]
    have back : prepared.mem.read32 (expansionWordAddress s - 16#64) =
        s.mem.read32 (expansionWordAddress s - 16#64) :=
      read32_of_cells _ (fun byte => kept _ (access.separated byte))
    rw [mem, address, read32_write32, reduced, back, scheduleWord, if_pos rotates, BitVec.xor_comm]
  · change (writeExpansionWord prepared).readReg64 .x22 = _
    rw [constant]
    exact nextConstant.trans (congrArg (· + 1#64) ((regs 22 (by decide)).trans pointer))
  · have more : i.val < 43 := by have := i.isLt; omega
    change prepared.pc = rotated.pc + 12#64 at mixedPC
    change rotated.pc = ready.pc + 56#64 at rotatePC
    change ready.pc = _ at readyPC
    change (writeExpansionWord prepared).pc = _
    rw [branch, if_pos more, mixedPC, rotatePC, readyPC, if_pos rotates]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro p outside away
    change (writeExpansionWord prepared).mem.cells p = _
    rw [mem, address]
    exact (write32_cells_outside _ _ _ _ away).trans (kept p outside)

end Crypto.AES128CTR.ARM64
