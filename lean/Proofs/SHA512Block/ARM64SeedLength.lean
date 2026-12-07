import Models.SHA512SeedImage
import Proofs.Poly1305.ARM64Replay
import Proofs.SHA512Block.SeedPadding

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

def seedLengthCode : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x19 64#64),
    .bitfield .W64 .UBFM .x10 .x9 61 63, .bitfield .W64 .UBFM .x11 .x9 61 60,
    .dataProc1 .W64 .REV .x10 .x10, .dataProc1 .W64 .REV .x11 .x11,
    .stp .W64 .x10 .x11 (.Offset .x21 112#64)]

def seedLengthImage := (Crypto.SHA512SeedImage.ARM64.final.drop 32).take 6

theorem seedLength_decodes :
    checkStraightLine (routineImage seedLengthImage) 0 seedLengthCode = true := by decide +kernel

def seedLengthRun (s : Arm64.State) := runDecoded seedLengthCode s

structure SeedLengthGrants (s : Arm64.State) : Prop where
  count : s.mem.read64 (s.readReg64 .x19 + 64#64) = 32#64
  read : s.mem.canRead (s.readReg64 .x19 + 64#64) 8 = true
  writeHigh : s.mem.canWrite (s.readReg64 .x21 + 112#64) 8 = true
  writeLow : s.mem.canWrite (s.readReg64 .x21 + 120#64) 8 = true

structure SeedLengthView (s out : Arm64.State) : Prop where
  memory : out.mem = (s.mem.write64 (s.readReg64 .x21 + 112#64) 0#64).write64
    (s.readReg64 .x21 + 120#64) 0x0001000000000000#64
  context : out.readReg64 .x19 = s.readReg64 .x19
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 24#64
  status : out.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedLength_effect (s : Arm64.State) (access : SeedLengthGrants s) :
    SeedLengthView s (seedLengthRun s) := by
  obtain ⟨count, read, high, low⟩ := access
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at count read high low
  have highValue : Arm64.rev64 (Arm64.evalBitfield .W64 .UBFM 0#64 32#64 61 63) = 0#64 := by decide +kernel
  have lowValue : Arm64.rev64 (Arm64.evalBitfield .W64 .UBFM 0#64 32#64 61 60) =
      0x0001000000000000#64 := by decide +kernel
  constructor <;>
    simp (config := {decide := true}) [seedLengthRun, seedLengthCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLdr, Arm64.execStp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized, count, read,
      high, low, highValue, lowValue, BitVec.add_assoc]

end Crypto.SHA512Block.ARM64
