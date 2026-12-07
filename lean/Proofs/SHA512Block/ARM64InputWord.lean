import Models.SHA512BlocksImage
import Proofs.SHA512Block.ARM64FirstRound

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

def loadWordCode : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x14 (.PostIndex .x1 8#64),
    .dataProc1 .W64 .REV .x14 .x14,
    .str .X64 .x14 (.PostIndex .x4 8#64)]

def loadWordLatch : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x15 .x15 1#12 false, .bCond .NE (-16#64)]

def loadWordImage := (Crypto.SHA512Blocks.Image.ARM64.drop 5).take 5

theorem loadWord_decodes :
    checkStraightLine (routineImage loadWordImage) 0 (loadWordCode ++ loadWordLatch) = true := by
  decide +kernel

def inputWord (s : Arm64.State) : Word := Arm64.rev64 (s.mem.read64 (s.readReg64 .x1))

structure LoadWordFrame (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem.write64 (s.readReg64 .x4) (inputWord s)
  source : out.readReg64 .x1 = s.readReg64 .x1 + 8#64
  destination : out.readReg64 .x4 = s.readReg64 .x4 + 8#64
  hash : out.readReg64 .x0 = s.readReg64 .x0
  count : out.readReg64 .x15 = s.readReg64 .x15
  blocks : out.readReg64 .x2 = s.readReg64 .x2
  pc : out.pc = s.pc + 12#64
  sp : out.sp = s.sp
  status : out.status = s.status

theorem loadWord_effect (s : Arm64.State) (source : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (destination : s.mem.canWrite (s.readReg64 .x4) 8 = true) :
    LoadWordFrame s (runDecoded loadWordCode s) := by
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at source destination
  constructor <;>
    simp (config := {decide := true}) [loadWordCode, inputWord, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setMem, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      source, destination, BitVec.add_assoc]

end Crypto.SHA512Block.ARM64
