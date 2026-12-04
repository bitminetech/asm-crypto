import Proofs.KzgFrToBytes.ARMCode
import Proofs.KzgFrToBytes.Bytes
import Proofs.ModularAdd.ARMMemory
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Kzg.FrToBytes.ARM64

open Arm64 (State rev64)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords decodedEvents)

def encoded (s : State) := runDecoded encodeCode s

def encodeEvents (pc stack output : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, stack, stack, [⟨false, stack, 8⟩, ⟨false, stack + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, stack, stack, [⟨false, stack + 16#64, 8⟩, ⟨false, stack + 24#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, stack, stack, []⟩,
   ⟨pc + 12#64, pc + 16#64, stack, stack, []⟩,
   ⟨pc + 16#64, pc + 20#64, stack, stack, []⟩,
   ⟨pc + 20#64, pc + 24#64, stack, stack, []⟩,
   ⟨pc + 24#64, pc + 28#64, stack, stack, [⟨true, output, 8⟩, ⟨true, output + 8#64, 8⟩]⟩,
   ⟨pc + 28#64, pc + 32#64, stack, stack, [⟨true, output + 16#64, 8⟩, ⟨true, output + 24#64, 8⟩]⟩]

structure EncodingFacts (s : State) : Prop where
  memory : (encoded s).mem = writeLimbs s.mem (s.readReg64 .x19) (reverseWords (readLimbs s.mem s.sp))
  stack : (encoded s).sp = s.sp
  status : (encoded s).status = s.status
  pc : (encoded s).pc = s.pc + 32#64
  trace : decodedEvents encodeCode s = encodeEvents s.pc s.sp (s.readReg64 .x19)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem encode_effect (s : State) (aligned : s.spAligned = true) (read : ReadBlock s.mem s.sp)
    (write : WriteBlock s.mem (s.readReg64 .x19)) : EncodingFacts s := by
  have nofault := read.first
  have read1 := read.second
  have read2 := read.third
  have read3 := read.fourth
  have write0 := write.first
  have write1 := write.second
  have write2 := write.third
  have write3 := write.fourth
  simp only [Arm64.State.spAligned] at aligned
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.Reg.x19, Arm64.RegFile.read] at write0 write1 write2 write3
  constructor <;> simp (config := {decide := true}) [encoded, encodeEvents, decodedEvents, instructionObservation, dataAccesses, Arm64.MemWidth.bytes,
    encodeCode, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execStp, Arm64.execDataProc1, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.spAligned, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x19,
    aligned, nofault, read1, read2, read3, write0, write1, write2, write3,
    writeLimbs, writeWords, wordAt, reverseWords, readLimbs, BitVec.add_assoc, BitVec.truncate_eq_setWidth]

end Crypto.Kzg.FrToBytes.ARM64
