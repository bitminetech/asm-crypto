import Proofs.BlsFpToBytes.ARMStandardCode
import Proofs.BlsFpNeg.ARM64Serial
import Proofs.BlsFpToBytes.Reversal
import Proofs.BlsFpMul.ARMCorrections
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpToBytes.ARM64.StandardCall

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def encoded (s : State) := runDecoded encodeCode s

def encodeEvents (pc stack output : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, stack, stack, [⟨false, stack, 8⟩, ⟨false, stack + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, stack, stack, [⟨false, stack + 16#64, 8⟩, ⟨false, stack + 24#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, stack, stack, [⟨false, stack + 32#64, 8⟩, ⟨false, stack + 40#64, 8⟩]⟩,
   ⟨pc + 12#64, pc + 16#64, stack, stack, []⟩,
   ⟨pc + 16#64, pc + 20#64, stack, stack, []⟩,
   ⟨pc + 20#64, pc + 24#64, stack, stack, []⟩,
   ⟨pc + 24#64, pc + 28#64, stack, stack, []⟩,
   ⟨pc + 28#64, pc + 32#64, stack, stack, []⟩,
   ⟨pc + 32#64, pc + 36#64, stack, stack, []⟩,
   ⟨pc + 36#64, pc + 40#64, stack, stack, [⟨true, output, 8⟩, ⟨true, output + 8#64, 8⟩]⟩,
   ⟨pc + 40#64, pc + 44#64, stack, stack, [⟨true, output + 16#64, 8⟩, ⟨true, output + 24#64, 8⟩]⟩,
   ⟨pc + 44#64, pc + 48#64, stack, stack, [⟨true, output + 32#64, 8⟩, ⟨true, output + 40#64, 8⟩]⟩]

structure EncodingFacts (s : State) : Prop where
  memory : (encoded s).mem = writeWords s.mem (s.readReg64 .x19) (reverseWords (readWords s.mem s.sp))
  stack : (encoded s).sp = s.sp
  status : (encoded s).status = s.status
  pc : (encoded s).pc = s.pc + 48#64
  trace : decodedEvents encodeCode s = encodeEvents s.pc s.sp (s.readReg64 .x19)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem encode_effect (s : State) (aligned : s.spAligned = true) (read : TableReads s.mem s.sp)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    EncodingFacts s := by
  have read0 := read.first
  have write0 := write 0
  have read1 := read.second
  have write1 := write 1
  have read2 := read.third
  have write2 := write 2
  have read3 := read.fourth
  have write3 := write 3
  have read4 := read.fifth
  have write4 := write 4
  have read5 := read.sixth
  have write5 := write 5
  simp only [Arm64.State.spAligned] at aligned
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.Reg.x19, Arm64.RegFile.read] at write0 write1 write2 write3 write4 write5
  constructor
  all_goals
    simp (config := {decide := true}) [encoded, encodeEvents, decodedEvents, instructionObservation, dataAccesses,
      Arm64.MemWidth.bytes, encodeCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.execStp, Arm64.execDataProc1, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.spAligned, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.x19, aligned, read0, read1, read2, read3, read4, read5,
      write0, write1, write2, write3, write4, write5, writeWords, Crypto.HMACSHA256.ARM64.writeWords,
      nthWord, reverseWords, readWords, BitVec.add_assoc, BitVec.truncate_eq_setWidth]

end Crypto.BlsFpToBytes.ARM64.StandardCall
