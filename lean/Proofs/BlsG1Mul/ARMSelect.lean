import Proofs.BlsG1Mul.ARMEntry
import Proofs.HMACSHA256.ARM64Memory

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1MulImage

def selectWord : List Instr :=
  [.ldr .W64 .X64 false .x11 (.RegOffset .x14 .x13 .UXTX 0),
   .ldr .W64 .X64 false .x12 (.RegOffset .x20 .x13 .UXTX 0),
   .addSubImm .W64 .SUBS .xzr .x10 0 false,
   .condSelect .W64 .CSEL .x11 .x12 .x11 .NE,
   .str .X64 .x11 (.RegOffset .x14 .x13 .UXTX 0)]

theorem selectWord_code :
    ((arm64Instructions.drop 65).take 5).mapM Crypto.Keccak256.ARM64.decodeChunk = some selectWord := by
  decide +kernel

def dst (s : State) := s.readReg64 .x14 + s.readReg64 .x13
def src (s : State) := s.readReg64 .x20 + s.readReg64 .x13

theorem selectWord_effect (s : State) (bit : Bool)
    (hbit : s.readReg64 .x10 = if bit then 1#64 else 0#64)
    (hr1 : s.mem.canRead (dst s) 8 = true)
    (hr2 : s.mem.canRead (src s) 8 = true)
    (hw : s.mem.canWrite (dst s) 8 = true) :
    (runDecoded selectWord s).mem =
      s.mem.write64 (dst s) (s.mem.read64 (if bit then src s else dst s)) := by
  have hb : s.regs.regs 10#5 = if bit then 1#64 else 0#64 := hbit
  simp (config := {decide := true}) [dst, src, State.readReg64, RegFile.read] at hr1 hr2 hw
  cases bit <;>
    simp (config := {decide := true}) [selectWord, dst, src, runDecoded,
      execInstWithSvc, execLdr, execStr, execCondSelect, ConditionHolds, execAddSubImm,
      evalAddSub, evalAddrMode, extendVal, State.spAligned, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, State.setMem, State.setPState,
      RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, hb, hr1, hr2, hw]

structure SelectFrame (s out : State) : Prop where
  stack : out.sp = s.sp
  output : out.readReg64 .x19 = s.readReg64 .x19
  point : out.readReg64 .x20 = s.readReg64 .x20
  index : out.readReg64 .x21 = s.readReg64 .x21
  scalar : out.readReg64 .x22 = s.readReg64 .x22
  bit : out.readReg64 .x10 = s.readReg64 .x10
  cursor : out.readReg64 .x13 = s.readReg64 .x13
  scratch : out.readReg64 .x14 = s.readReg64 .x14
  status : out.status = s.status
  pc : out.pc = s.pc + 20#64

theorem selectWord_frame (s : State) (bit : Bool)
    (hbit : s.readReg64 .x10 = if bit then 1#64 else 0#64)
    (hr1 : s.mem.canRead (dst s) 8 = true)
    (hr2 : s.mem.canRead (src s) 8 = true)
    (hw : s.mem.canWrite (dst s) 8 = true) :
    SelectFrame s (runDecoded selectWord s) := by
  have hb : s.regs.regs 10#5 = if bit then 1#64 else 0#64 := hbit
  simp (config := {decide := true}) [dst, src, State.readReg64, RegFile.read] at hr1 hr2 hw
  cases bit <;> constructor <;>
    simp (config := {decide := true}) [selectWord, dst, src, runDecoded,
      execInstWithSvc, execLdr, execStr, execCondSelect, ConditionHolds, execAddSubImm,
      evalAddSub, evalAddrMode, extendVal, State.spAligned, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, State.setMem, State.setPState,
      RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, hb, hr1, hr2, hw,
      BitVec.add_assoc]

#print axioms selectWord_frame

#print axioms selectWord_code
#print axioms selectWord_effect
end Crypto.BlsG1Mul.ARM64
