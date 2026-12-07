import Reference.SHA512Block
import Models.SHA512SeedImage
import Proofs.Poly1305.ARM64Replay

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

def seedMarkerCode : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x19 64#64), .logicalImm .W64 .AND .x10 .x9 127#64,
    .moveWide .W32 .MOVZ .x11 128#16 0, .str .B8 .x11 (.RegOffset .x21 .x10 .UXTX 0),
    .addSubImm .W64 .ADD .x10 .x10 1#12 false]

private def markerImage := routineImage ((Crypto.SHA512SeedImage.ARM64.final.drop 10).take 5)

theorem seedMarker_decodes : checkStraightLine markerImage 0 seedMarkerCode = true := by decide +kernel

structure SeedMarkerGrants (s : Arm64.State) : Prop where
  count : s.mem.read64 (s.readReg64 .x19 + 64#64) = 32#64
  read : s.mem.canRead (s.readReg64 .x19 + 64#64) 8 = true
  write : s.mem.canWrite (s.readReg64 .x21 + 32#64) 1 = true

structure SeedMarkerView (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem.write8 (s.readReg64 .x21 + 32#64) 128
  context : out.readReg64 .x19 = s.readReg64 .x19
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x20 = s.readReg64 .x20
  count : out.readReg64 .x9 = 32#64
  cursor : out.readReg64 .x10 = 33#64
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 20#64
  status : out.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedMarker_effect (s : Arm64.State) (access : SeedMarkerGrants s) :
    SeedMarkerView s (runDecoded seedMarkerCode s) := by
  obtain ⟨count, read, write⟩ := access
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at count read write
  have mask : Arm64.evalLogical .W64 .AND 32#64 127#64 Arm64.PState.zero = (32#64, none) := rfl
  constructor <;>
    simp (config := {decide := true}) [seedMarkerCode, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
      Arm64.execStr, Arm64.execLogicalImm, Arm64.execMoveWide, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.evalAddrMode, Arm64.extendVal, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized, addWithCarry64_add,
      count, read, write, mask, BitVec.add_assoc]

end Crypto.SHA512Block.ARM64
