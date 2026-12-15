import Proofs.Secp256k1PointAffine.ARMFrame
import Proofs.ModularAdd.ARMMemory
import Proofs.P256PointLoad.WordMemory
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs WriteBlock wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxHeartbeats 7500000
set_option maxRecDepth 16000

structure PointersSaved (s t : State) : Prop where
  output : t.readReg64 .x19 = s.readReg64 .x1
  input : t.readReg64 .x20 = s.readReg64 .x0
  modulus : t.readReg64 .x21 = s.pc + 0x5bc#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 12#64
  live : t.status = s.status
  x23 : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  x24 : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  x25 : t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25)
  x26 : t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26)
  x27 : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  x28 : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)

theorem save_pointers (s : State) : PointersSaved s (runDecoded savePointers s) := by
  constructor <;> simp (config := {decide := true}) [savePointers, move, runDecoded,
    Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x1, Arm64.Reg.x0, Arm64.Reg.x19,
    Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.xzr, BitVec.add_assoc]

def ordinaryOne : Words := ⟨1, 0, 0, 0⟩

structure Seeded (s t : State) : Prop where
  memory : t.mem = writeLimbs s.mem (s.sp + 32#64) ordinaryOne
  frame : FrameRegisters s t
  pc : t.pc = s.pc + 12#64
  live : t.status = s.status

theorem initialize_one (s : State) (aligned : (s.sp &&& 15#64) = 0) (writable : WriteBlock s.mem (s.sp + 32#64)) :
    Seeded s (runDecoded initializeOne s) := by
  obtain ⟨a, b, c, d⟩ := writable
  simp only [BitVec.add_zero, BitVec.add_assoc] at a b c d
  change s.mem.canWrite (s.sp + 40#64) 8 = true at b
  change s.mem.canWrite (s.sp + 48#64) 8 = true at c
  change s.mem.canWrite (s.sp + 56#64) 8 = true at d
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [Arm64.State.spAligned, aligned, initializeOne, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.execStp,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x13, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21,
      Arm64.Reg.xzr, BitVec.add_assoc, writeLimbs, ordinaryOne, wordAt, writeWords, canWrite_write64,
      a, b, c, d]

structure PowerPrepared (s t : State) : Prop where
  output : t.readReg64 .x3 = s.sp
  input : t.readReg64 .x0 = s.readReg64 .x20 + 64#64
  exponent : t.readReg64 .x1 = s.pc + 0x6f4#64
  modulus : t.readReg64 .x2 = s.readReg64 .x21
  frame : FrameRegisters s t
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 16#64
  live : t.status = s.status

theorem prepare_power (s : State) : PowerPrepared s (runDecoded powerArguments s) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [powerArguments, move, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.x3, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x19,
      Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.xzr, BitVec.add_assoc]

end Crypto.Secp256k1.PointAffine.ARM64
