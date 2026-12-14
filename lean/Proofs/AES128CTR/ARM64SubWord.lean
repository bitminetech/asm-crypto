import Proofs.AES128CTR.ARM64SubWordPrepare
import Proofs.AES128CTR.ARM64Bitslice
import Proofs.AES128CTR.ARM64SboxABI
import Proofs.AES128CTR.SubWord

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

def subWordPlanes (s : Arm64.State) (buffer : BitVec 64) : Words :=
  fun i => s.mem.read64 (buffer + BitVec.ofNat 64 (8 * i.val))

def subWordBitsliceEntry (s : Arm64.State) (direction : BitVec 16) (disp : BitVec 64) : Arm64.State :=
  runDecoded (subWordArguments direction ++ [.bl disp]) s

def subWordBitslice (s : Arm64.State) (direction : BitVec 16) (disp : BitVec 64) : Arm64.State :=
  executeBitslice (subWordBitsliceEntry s direction disp)

def subWordSboxEntry (s : Arm64.State) : Arm64.State :=
  runDecoded [subWordSboxArgument, .bl 0x580#64] s

structure SubWordBitsliceAccess (s : Arm64.State) (direction : BitVec 16) (disp : BitVec 64) : Prop where
  reads : FixedBitsliceReads (subWordBitsliceEntry s direction disp) (direction.zeroExtend 64)
  writes : ∀ i : Fin 8,
    s.mem.canWrite (subWordBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 4096 in
theorem subword_bitslice_entry (s : Arm64.State) (direction : BitVec 16) (disp : BitVec 64) :
    let out := subWordBitsliceEntry s direction disp
    bitsliceBuffer out = subWordBuffer s ∧ out.readReg64 .x1 = s.pc + 4#64 + subWordDirectionDisplacement direction ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .lr = s.pc + 12#64 ∧
      out.readReg64 .x22 = s.readReg64 .x22 := by
  obtain ⟨data, mode, mem, sp, status, pc, rcon⟩ := subword_arguments_effect s direction
  have split : subWordBitsliceEntry s direction disp =
      runDecoded [.bl disp] (runDecoded (subWordArguments direction) s) := rfl
  rw [split, call_step]
  refine ⟨data, mode, mem, sp, status, ?_, rcon⟩
  change (runDecoded (subWordArguments direction) s).pc + 4#64 = _
  rw [pc]
  simp [BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem subword_bitslice_effect (s : Arm64.State) (direction : BitVec 16) (disp : BitVec 64)
    (access : SubWordBitsliceAccess s direction disp) :
    let out := subWordBitslice s direction disp
    let convert := if direction.zeroExtend 64 = 0#64 then bitslice else unbitslice
    subWordPlanes out (subWordBuffer s) = convert (subWordPlanes s (subWordBuffer s)) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 12#64 ∧
      out.readReg64 .x22 = s.readReg64 .x22 := by
  let entry := subWordBitsliceEntry s direction disp
  obtain ⟨buffer, mode, mem, sp, live, link, rcon⟩ := subword_bitslice_entry s direction disp
  have writes (i : Fin 8) : entry.mem.canWrite (bitsliceBuffer entry + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [buffer, mem]
    exact access.writes i
  obtain ⟨written, pc, stack, status⟩ := bitslice_effect entry access.reads.toBitsliceReads writes
  have kept := (bitslice_register_frame entry).regs 22 (by decide)
  refine ⟨?_, stack.trans sp, status.trans live, pc.trans link, kept.trans rcon⟩
  funext i
  change (executeBitslice entry).mem.read64 (subWordBuffer s + BitVec.ofNat 64 (8 * i.val)) = _
  rw [written, access.reads.value, buffer, mem, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have same : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [same]
  split <;> rfl

theorem subword_sbox_entry_effect (s : Arm64.State) :
    let out := subWordSboxEntry s
    sboxBuffer out = subWordBuffer s ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.readReg64 .lr = s.pc + 8#64 ∧ out.readReg64 .x22 = s.readReg64 .x22 := by
  simp (config := {decide := true}) [subWordSboxEntry, subWordSboxArgument, runDecoded, sboxBuffer, subWordBuffer,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Crypto.ARM64.Imported.addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

def subWordSubstitute (s : Arm64.State) : Arm64.State := executeSbox (subWordSboxEntry s)

theorem subword_sbox_effect (s : Arm64.State) (access : SboxAccess (subWordSboxEntry s)) :
    let out := subWordSubstitute s
    subWordPlanes out (subWordBuffer s) = substitute (subWordPlanes s (subWordBuffer s)) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 8#64 ∧
      out.readReg64 .x22 = s.readReg64 .x22 := by
  let entry := subWordSboxEntry s
  obtain ⟨buffer, mem, sp, status, pc, rcon⟩ := subword_sbox_entry_effect s
  obtain ⟨words, stack, live, next, _, _, _, _⟩ := sbox_execution_effect entry access
  refine ⟨?_, stack.trans sp, live.trans status, next.trans pc, ((sbox_register_frame entry access).regs 22 (by decide)).trans rcon⟩
  change readPlanes (executeSbox entry).mem (subWordBuffer s) = _
  rw [← buffer, words, mem, buffer]
  rfl

def subWordForward (s : Arm64.State) := subWordBitslice s 0 0x248#64
def subWordMiddle (s : Arm64.State) := subWordSubstitute (subWordForward s)
def executeSubWord (s : Arm64.State) := subWordBitslice (subWordMiddle s) 1 0x234#64

structure SubWordAccess (s : Arm64.State) : Prop where
  forward : SubWordBitsliceAccess s 0 0x248#64
  middle : SboxAccess (subWordSboxEntry (subWordForward s))
  inverse : SubWordBitsliceAccess (subWordMiddle s) 1 0x234#64

attribute [local irreducible] executeBitslice executeSbox subWordBitslice subWordSubstitute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem subword_execution_effect (s : Arm64.State) (access : SubWordAccess s) :
    let out := executeSubWord s
    ((subWordPlanes out (subWordBuffer s)) 0).setWidth 32 =
      subWord32 (((subWordPlanes s (subWordBuffer s)) 0).setWidth 32) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 32#64 ∧
      out.readReg64 .x22 = s.readReg64 .x22 := by
  let forward := subWordForward s
  let substitute := subWordMiddle s
  let out := executeSubWord s
  obtain ⟨encoded, forwardSP, forwardLive, forwardPC, forwardRcon⟩ := subword_bitslice_effect s 0 0x248#64 access.forward
  obtain ⟨subbed, subSP, subLive, subPC, subRcon⟩ := subword_sbox_effect forward access.middle
  obtain ⟨decoded, outSP, outLive, outPC, outRcon⟩ := subword_bitslice_effect substitute 1 0x234#64 access.inverse
  have sameBuffer : subWordBuffer forward = subWordBuffer s := congrArg (· + 176#64) forwardSP
  have stillBuffer : subWordBuffer substitute = subWordBuffer s := congrArg (· + 176#64) (subSP.trans forwardSP)
  refine ⟨?_, outSP.trans (subSP.trans forwardSP), outLive.trans (subLive.trans forwardLive), ?_,
    outRcon.trans (subRcon.trans forwardRcon)⟩
  · change (subWordPlanes out (subWordBuffer s) 0).setWidth 32 = _
    have bits : subWordPlanes forward (subWordBuffer s) = bitslice (subWordPlanes s (subWordBuffer s)) := encoded
    have sub : subWordPlanes substitute (subWordBuffer s) =
        Crypto.AES128CTR.substitute (bitslice (subWordPlanes s (subWordBuffer s))) := by
      change subWordPlanes substitute (subWordBuffer forward) = _ at subbed
      rw [sameBuffer, bits] at subbed
      exact subbed
    change subWordPlanes out (subWordBuffer substitute) = unbitslice (subWordPlanes substitute (subWordBuffer substitute)) at decoded
    rw [stillBuffer, sub] at decoded
    rw [decoded, firstWord_substitute]
  · change out.pc = _
    have middlePC : substitute.pc = forward.pc + 8#64 := subPC
    have firstPC : forward.pc = s.pc + 12#64 := forwardPC
    rw [show out.pc = _ from outPC, middlePC, firstPC]
    simp [BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
