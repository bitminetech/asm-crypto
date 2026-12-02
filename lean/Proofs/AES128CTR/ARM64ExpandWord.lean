import Proofs.AES128CTR.ARM64Code
import Proofs.AES128CTR.KeySchedule
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add carry64_sub_ge)
open Crypto.Keccak256.ARM64 (decodeChunk)

def expansionWordAddress (s : Arm64.State) : BitVec 64 := s.sp + (s.readReg64 .x21 <<< 2)

private def wordAddressCode : Arm64.Instr := .addSubExt .W64 .ADD .x9 .sp .x21 .UXTX 2
private def readBack : Arm64.Instr := .ldr .W32 .W32 false .x10 (.UnscaledOffset .x9 (-16#64))
private def xorBack : Arm64.Instr := .logicalShift .W32 .EOR .x23 .x23 .x10 .LSL 0
private def storeNext : Arm64.Instr := .str .W32 .x23 (.Offset .x9 0)

def appendWordCode : List Arm64.Instr := [wordAddressCode, readBack, xorBack, storeNext]

def expandWordControl : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x21 .x21 1#12 false, .addSubImm .W64 .SUBS .xzr .x21 44#12 false, .bCond .CC (-108#64)]

theorem expand_word_bound :
    ((expandInstructions.drop (0x8c / 4)).take 7).mapM decodeChunk = some (appendWordCode ++ expandWordControl) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem append_word_at (s : Arm64.State) (a : BitVec 64)
    (readable : s.mem.canRead (a - 16#64) 4 = true) (writable : s.mem.canWrite a 4 = true) :
    let data := s.mem.read32 (a - 16#64)
    let value := s.readReg32 .x23 ^^^ data
    let out := runDecoded [readBack, xorBack, storeNext] ((s.writeReg64 .x9 a).advancePC)
    out.mem = s.mem.write32 a value ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 16#64 := by
  let ready := (s.writeReg64 .x9 a).advancePC
  let data := s.mem.read32 (a - 16#64)
  let loaded := (ready.writeReg64 .x10 (data.zeroExtend 64)).advancePC
  let value := s.readReg32 .x23 ^^^ data
  let keyed := (loaded.writeReg64 .x23 (value.zeroExtend 64)).advancePC
  have read : runDecoded [readBack] ready = loaded := by
    have permitted : s.mem.canRead (a + 18446744073709551600#64) 4 = true := by
      simpa [BitVec.sub_eq_add_neg] using readable
    simp (config := {decide := true}) [readBack, ready, loaded, data, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
      BitVec.sub_eq_add_neg, permitted]
  have xored : runDecoded [xorBack] loaded = keyed := by
    simp (config := {decide := true}) [xorBack, ready, loaded, keyed, value, runDecoded, Arm64.execInstWithSvc,
      Arm64.evalLogical, Arm64.State.readReg, Arm64.State.readReg32, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.shiftVal, Arm64.shift32, BitVec.truncate_eq_setWidth]
  have written : runDecoded [storeNext] keyed = (keyed.setMem (s.mem.write32 a value)).advancePC := by
    simp (config := {decide := true}) [storeNext, ready, loaded, keyed, runDecoded, Arm64.execInstWithSvc,
      Arm64.execStr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Memory.writeSized, BitVec.truncate_eq_setWidth, writable]
  change let out := runDecoded [readBack, xorBack, storeNext] ready; _
  have stages : runDecoded [readBack, xorBack, storeNext] ready =
      runDecoded [storeNext] (runDecoded [xorBack] (runDecoded [readBack] ready)) := rfl
  rw [stages, read, xored, written]
  simp (config := {decide := true}) [keyed, loaded, ready, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setMem, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, value, data]

theorem append_word_effect (s : Arm64.State)
    (readable : s.mem.canRead (expansionWordAddress s - 16#64) 4 = true)
    (writable : s.mem.canWrite (expansionWordAddress s) 4 = true) :
    let out := runDecoded appendWordCode s
    let value := s.readReg32 .x23 ^^^ s.mem.read32 (expansionWordAddress s - 16#64)
    out.mem = s.mem.write32 (expansionWordAddress s) value ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 16#64 := by
  have addressChange :
      runDecoded [wordAddressCode] s = (s.writeReg64 .x9 (expansionWordAddress s)).advancePC := by
    simp [wordAddressCode, runDecoded, expansionWordAddress, Arm64.execInstWithSvc, Arm64.execAddSubExt,
      Arm64.evalAddSub, Arm64.extendVal, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
  have split : runDecoded appendWordCode s =
      runDecoded [readBack, xorBack, storeNext] (runDecoded [wordAddressCode] s) := rfl
  rw [split, addressChange]
  exact append_word_at s (expansionWordAddress s) readable writable

theorem expand_word_control_effect (s : Arm64.State) (i : Fin 44)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    let out := runDecoded expandWordControl s
    out.readReg64 .x21 = BitVec.ofNat 64 (i.val + 1) ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = (if i.val < 43 then s.pc - 100#64 else s.pc + 12#64) := by
  have next : s.readReg64 .x21 + 1#64 = BitVec.ofNat 64 (i.val + 1) := by rw [index, BitVec.ofNat_add]
  change s.regs.regs 21#5 + 1#64 = _ at next
  have carry := carry64_sub_ge (BitVec.ofNat 64 (i.val + 1)) 44#64
  change (Arm64.AddWithCarry64 (BitVec.ofNat 64 (i.val + 1)) 18446744073709551571#64 true).2.c =
    decide (44 ≤ (BitVec.ofNat 64 (i.val + 1)).toNat) at carry
  have fits : i.val + 1 < 2 ^ 64 := by have := i.isLt; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at carry
  by_cases more : i.val < 43
  · have below : ¬44 ≤ i.val + 1 := by omega
    simp (config := {decide := true}) [expandWordControl, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState, Arm64.State.setPC,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.ConditionHolds, addWithCarry64_add, next, carry, more, below,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · have above : 44 ≤ i.val + 1 := by omega
    simp (config := {decide := true}) [expandWordControl, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.ConditionHolds, addWithCarry64_add, next, carry, more, above,
      BitVec.add_assoc]

theorem append_schedule_word (s : Arm64.State) (index : Nat) (prev : BitVec 32)
    (value : s.readReg32 .x23 = if index % 4 = 0 then
      subWord32 (prev.rotateRight 8) ^^^
        (Nat.repeat EthLib.Cryptography.Aes.xtimes (index / 4 - 1) 1).toBitVec.zeroExtend 32 else prev)
    (readable : s.mem.canRead (expansionWordAddress s - 16#64) 4 = true)
    (writable : s.mem.canWrite (expansionWordAddress s) 4 = true) :
    let out := runDecoded appendWordCode s
    out.mem = s.mem.write32 (expansionWordAddress s)
      (scheduleWord index prev (s.mem.read32 (expansionWordAddress s - 16#64))
        (Nat.repeat EthLib.Cryptography.Aes.xtimes (index / 4 - 1) 1)) := by
  obtain ⟨written, _, _, _, _, _, _⟩ := append_word_effect s readable writable
  dsimp only
  rw [written, value, scheduleWord]
  exact congrArg (s.mem.write32 (expansionWordAddress s)) (BitVec.xor_comm _ _)

end Crypto.AES128CTR.ARM64
