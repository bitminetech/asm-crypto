import Proofs.SHA512Block.ARM64SeedLength

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

structure LengthGrants (s : Arm64.State) (bytes : Word) : Prop where
  count : s.mem.read64 (s.readReg64 .x19 + 64#64) = bytes
  read : s.mem.canRead (s.readReg64 .x19 + 64#64) 8 = true
  writeHigh : s.mem.canWrite (s.readReg64 .x21 + 112#64) 8 = true
  writeLow : s.mem.canWrite (s.readReg64 .x21 + 120#64) 8 = true

structure LengthView (s out : Arm64.State) (bytes : Word) : Prop where
  memory : out.mem = (s.mem.write64 (s.readReg64 .x21 + 112#64) (Arm64.rev64 (bytes >>> 61))).write64
    (s.readReg64 .x21 + 120#64) (Arm64.rev64 (bytes <<< 3))
  context : out.readReg64 .x19 = s.readReg64 .x19
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 24#64
  status : out.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem length_effect (s : Arm64.State) (bytes : Word) (access : LengthGrants s bytes) :
    LengthView s (seedLengthRun s) bytes := by
  obtain ⟨count, read, high, low⟩ := access
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at count read high low
  have highValue : Arm64.rev64 (Arm64.evalBitfield .W64 .UBFM 0#64 bytes 61 63) = Arm64.rev64 (bytes >>> 61) := rfl
  have lowValue : Arm64.rev64 (Arm64.evalBitfield .W64 .UBFM 0#64 bytes 61 60) =
      Arm64.rev64 (bytes <<< 3) := rfl
  constructor <;>
    simp (config := {decide := true}) [seedLengthRun, seedLengthCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLdr, Arm64.execStp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized, count, read,
      high, low, highValue, lowValue, BitVec.add_assoc]

end Crypto.SHA512OneShot.ARM64
