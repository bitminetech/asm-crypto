import Proofs.AES128CTR.ARM64ExpandEntry
import Proofs.AES128CTR.ARM64SubWord
import Proofs.AES128CTR.SchedulePlanes
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside writeWords_canRead writeWords_canWrite)
open Crypto.Keccak256.ARM64 (decodeChunk)

def roundBlockAddress (s : Arm64.State) : BitVec 64 := s.sp + (s.readReg64 .x21 <<< 4)
def roundOutputAddress (s : Arm64.State) : BitVec 64 := s.readReg64 .x20 + (s.readReg64 .x21 <<< 6)

def loadRoundWords : List Arm64.Instr :=
  [.addSubExt .W64 .ADD .x9 .sp .x21 .UXTX 4,
    .ldp .W64 false .x10 .x11 (.Offset .x9 0),
    .addSubShift .W64 .ADD .x0 .x20 .x21 .LSL 6]

def copyRoundWords : List Arm64.Instr :=
  [.stp .W64 .x10 .x11 (.Offset .x0 0), .stp .W64 .x10 .x11 (.Offset .x0 16),
    .stp .W64 .x10 .x11 (.Offset .x0 32), .stp .W64 .x10 .x11 (.Offset .x0 48)]

def roundBitsliceCall : List Arm64.Instr := [.moveWide .W64 .MOVZ .x1 0#16 0, .bl 0x1e4#64]

set_option maxRecDepth 4096 in
theorem schedule_copy_bound :
    ((expandInstructions.drop (0xac / 4)).take 9).mapM decodeChunk =
      some (loadRoundWords ++ copyRoundWords ++ roundBitsliceCall) := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem load_round_effect (s : Arm64.State)
    (low : s.mem.canRead (roundBlockAddress s) 8 = true)
    (high : s.mem.canRead (roundBlockAddress s + 8#64) 8 = true) :
    let out := runDecoded loadRoundWords s
    out.readReg64 .x10 = s.mem.read64 (roundBlockAddress s) ∧
      out.readReg64 .x11 = s.mem.read64 (roundBlockAddress s + 8#64) ∧
      out.readReg64 .x0 = roundOutputAddress s ∧ out.mem = s.mem ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 12#64 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 := by
  simp (config := {decide := true}) [roundBlockAddress, Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at low high
  simp (config := {decide := true}) [loadRoundWords, roundOutputAddress, roundBlockAddress, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execAddSubExt, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.extendVal, addWithCarry64_add, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, low, high, BitVec.add_assoc]

def replicatedRound (s : Arm64.State) (i : Nat) : BitVec 64 :=
  if i % 2 = 0 then s.readReg64 .x10 else s.readReg64 .x11

theorem copy_round_effect (s : Arm64.State)
    (writable : ∀ i : Fin 8, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded copyRoundWords s
    out.mem = writeWords s.mem (s.readReg64 .x0) (replicatedRound s) 8 ∧
      out.regs = s.regs ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 16#64 := by
  have w0 : s.mem.canWrite (s.readReg64 .x0) 8 = true := by simpa using writable 0
  have w1 : s.mem.canWrite (s.readReg64 .x0 + 8#64) 8 = true := writable 1
  have w2 : s.mem.canWrite (s.readReg64 .x0 + 16#64) 8 = true := writable 2
  have w3 : s.mem.canWrite (s.readReg64 .x0 + 24#64) 8 = true := writable 3
  have w4 : s.mem.canWrite (s.readReg64 .x0 + 32#64) 8 = true := writable 4
  have w5 : s.mem.canWrite (s.readReg64 .x0 + 40#64) 8 = true := writable 5
  have w6 : s.mem.canWrite (s.readReg64 .x0 + 48#64) 8 = true := writable 6
  have w7 : s.mem.canWrite (s.readReg64 .x0 + 56#64) 8 = true := writable 7
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at w0 w1 w2 w3 w4 w5 w6 w7
  simp (config := {decide := true}) [copyRoundWords, replicatedRound, runDecoded, writeWords, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.setMem, Arm64.State.advancePC,
    Arm64.Memory.writeSized, BitVec.add_assoc,
    w0, w1, w2, w3, w4, w5, w6, w7]

theorem copy_round_words (s : Arm64.State)
    (writable : ∀ i : Fin 8, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    subWordPlanes (runDecoded copyRoundWords s) (s.readReg64 .x0) = fun i => replicatedRound s i.val := by
  funext i
  change (runDecoded copyRoundWords s).mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) = _
  rw [(copy_round_effect s writable).1, writeWords_word _ _ _ _ _ i.isLt (by decide)]

def expandRoundStaged (s : Arm64.State) : Arm64.State := runDecoded copyRoundWords (runDecoded loadRoundWords s)
def expandRoundEntry (s : Arm64.State) : Arm64.State := runDecoded roundBitsliceCall (expandRoundStaged s)
def expandRound (s : Arm64.State) : Arm64.State := executeBitslice (expandRoundEntry s)

def duplicatedKey (s : Arm64.State) : Words := fun i =>
  s.mem.read64 (roundBlockAddress s + BitVec.ofNat 64 (8 * (i.val % 2)))

structure ExpandRoundMemory (s out : Arm64.State) : Prop where
  outside : ∀ p, 64 ≤ (p - roundOutputAddress s).toNat → out.mem.cells p = s.mem.cells p
  readable : ∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true
  writable : ∀ p n, out.mem.canWrite p n = s.mem.canWrite p n

structure ExpandRoundAccess (s : Arm64.State) : Prop where
  low : s.mem.canRead (roundBlockAddress s) 8 = true
  high : s.mem.canRead (roundBlockAddress s + 8#64) 8 = true
  output : ∀ i : Fin 8, s.mem.canWrite (roundOutputAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  literal : BitsliceReads (expandRoundEntry s)

theorem round_call_effect (s : Arm64.State) :
    let out := runDecoded roundBitsliceCall s
    bitsliceBuffer out = s.readReg64 .x0 ∧ out.readReg64 .x1 = 0#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .lr = s.pc + 8#64 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 := by
  simp (config := {decide := true}) [roundBitsliceCall, runDecoded, bitsliceBuffer, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

attribute [local irreducible] executeBitslice

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem expand_round_effect (s : Arm64.State) (access : ExpandRoundAccess s) :
    let out := expandRound s
    subWordPlanes out (roundOutputAddress s) = bitslice (duplicatedKey s) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 36#64 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧ ExpandRoundMemory s out := by
  let loaded := runDecoded loadRoundWords s
  let staged := expandRoundStaged s
  let entry := expandRoundEntry s
  obtain ⟨low, high, target, mem, stack, live, pc, schedule, index⟩ := load_round_effect s access.low access.high
  have allowed (i : Fin 8) : loaded.mem.canWrite (loaded.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [target, mem]
    exact access.output i
  obtain ⟨temporary, regs, stagedSP, stagedLive, stagedPC⟩ := copy_round_effect loaded allowed
  change staged.regs = loaded.regs at regs
  have saved (r : BitVec 5) : staged.readReg64 (.gpr r) = loaded.readReg64 (.gpr r) := by
    simp only [Arm64.State.readReg64, regs]
  obtain ⟨buf, mode, entryMem, entrySP, entryLive, returnAddr, entrySchedule, entryIndex⟩ := round_call_effect staged
  have base : bitsliceBuffer entry = roundOutputAddress s := buf.trans ((saved 0).trans target)
  have result (i : Fin 8) : entry.mem.canWrite (bitsliceBuffer entry + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change entry.mem = staged.mem at entryMem
    change staged.mem = _ at temporary
    rw [base, entryMem, temporary, Crypto.HMACSHA256.ARM64.writeWords_canWrite, mem]
    exact access.output i
  obtain ⟨outMem, outPC, outSP, outLive⟩ := bitslice_effect entry access.literal result
  have entryWords : subWordPlanes entry (bitsliceBuffer entry) = duplicatedKey s := by
    have all : subWordPlanes staged (loaded.readReg64 .x0) = fun i => replicatedRound loaded i.val :=
      copy_round_words loaded allowed
    have address : bitsliceBuffer entry = loaded.readReg64 .x0 := buf.trans (saved 0)
    funext i
    change entry.mem.read64 (bitsliceBuffer entry + BitVec.ofNat 64 (8 * i.val)) = _
    rw [address]
    change entry.mem = staged.mem at entryMem
    rw [entryMem]
    change subWordPlanes staged (loaded.readReg64 .x0) i = _
    rw [congrFun all i]
    have bit : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    rcases bit with zero | one
    · simpa [replicatedRound, duplicatedKey, zero] using (show loaded.readReg64 .x10 = _ from low)
    · simpa [replicatedRound, duplicatedKey, one] using (show loaded.readReg64 .x11 = _ from high)
  let frame := bitslice_register_frame entry
  refine ⟨?_, outSP.trans (entrySP.trans (stagedSP.trans stack)), outLive.trans (entryLive.trans (stagedLive.trans live)),
    ?_, (frame.regs 20 (by decide)).trans (entrySchedule.trans ((saved 20).trans schedule)),
    (frame.regs 21 (by decide)).trans (entryIndex.trans ((saved 21).trans index)), ⟨?_, ?_, ?_⟩⟩
  · funext i
    change (executeBitslice entry).mem.read64 (roundOutputAddress s + BitVec.ofNat 64 (8 * i.val)) = _
    change entry.readReg64 .x1 = 0#64 at mode
    rw [← base, outMem, mode, if_pos rfl, writeWords_word _ _ _ _ _ i.isLt (by decide)]
    change bitslice (subWordPlanes entry (bitsliceBuffer entry)) (Fin.ofNat 8 i.val) = _
    rw [entryWords, show Fin.ofNat 8 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  · change (executeBitslice entry).pc = _
    change entry.readReg64 .lr = _ at returnAddr
    rw [outPC, returnAddr]
    change staged.pc = _ at stagedPC
    change loaded.pc = _ at pc
    rw [stagedPC, pc]
    simp [BitVec.add_assoc]
  · intro p outside
    change (executeBitslice entry).mem.cells p = s.mem.cells p
    have place : loaded.readReg64 .x0 = roundOutputAddress s := target
    change entry.mem = staged.mem at entryMem
    change staged.mem = _ at temporary
    rw [outMem, base, entryMem, temporary, place, mem]
    exact (writeWords_outside _ _ _ _ _ outside).trans (writeWords_outside _ _ _ _ _ outside)
  · intro p n read
    change (executeBitslice entry).mem.canRead p n = true
    change entry.mem = staged.mem at entryMem
    change staged.mem = _ at temporary
    rw [outMem, entryMem, temporary, mem]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ read)
  · intro p n
    change (executeBitslice entry).mem.canWrite p n = s.mem.canWrite p n
    change entry.mem = staged.mem at entryMem
    change staged.mem = _ at temporary
    rw [outMem, writeWords_canWrite, entryMem, temporary, writeWords_canWrite, mem]

end Crypto.AES128CTR.ARM64
