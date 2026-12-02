import Proofs.AES128CTR.ARM64Counter
import Proofs.AES128CTR.CounterEncoding

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

def loadCounterCode : List Arm64.Instr :=
  [.ldp .W64 false .x24 .x25 (.Offset .x1 0),
   .dataProc1 .W64 .REV .x24 .x24,
   .dataProc1 .W64 .REV .x25 .x25]

def storeCounterCode : List Arm64.Instr :=
  [.dataProc1 .W64 .REV .x10 .x24,
   .dataProc1 .W64 .REV .x11 .x25,
   .addSubExt .W64 .ADD .x12 .sp .x9 .UXTX 0,
   .stp .W64 .x10 .x11 (.Offset .x12 0)]

theorem counter_io_bound :
    checkStraightLine (routineImage ctrXorInstructions) 0x34 loadCounterCode = true ∧
    checkStraightLine (routineImage ctrXorInstructions) 0x48 storeCounterCode = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem load_counter_effect (s : Arm64.State)
    (high : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (low : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true) :
    let out := runDecoded loadCounterCode s
    counterRegisters out = readCounter s.mem (s.readReg64 .x1) ∧ out.mem = s.mem ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 12#64 := by
  simp (config := {decide := true}) [loadCounterCode, runDecoded, counterRegisters, readCounter,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execDataProc1, Arm64.checkAddrSPAligned,
    Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized,
    Arm64.State.writeReg, Arm64.State.readReg, Arm64.Reg.x1, Arm64.Reg.x24, Arm64.Reg.x25,
    high, low, BitVec.add_assoc]

def stagingAddress (s : Arm64.State) : BitVec 64 := s.sp + s.readReg64 .x9

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem store_counter_effect (s : Arm64.State)
    (high : s.mem.canWrite (stagingAddress s) 8 = true)
    (low : s.mem.canWrite (stagingAddress s + 8#64) 8 = true) :
    let out := runDecoded storeCounterCode s
    let address := stagingAddress s
    out.mem = (s.mem.write64 address (Arm64.rev64 (s.readReg64 .x24))).write64
      (address + 8#64) (Arm64.rev64 (s.readReg64 .x25)) ∧
      counterRegisters out = counterRegisters s ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = s.pc + 16#64 := by
  simp only [stagingAddress, Arm64.Reg.x9, BitVec.add_assoc] at high low
  simp (config := {decide := true}) [storeCounterCode, runDecoded, counterRegisters, stagingAddress,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.execDataProc1, Arm64.execAddSubExt,
    Arm64.evalAddSub, Arm64.extendVal, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.State.writeReg,
    Arm64.State.readReg, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    Arm64.Reg.x24, Arm64.Reg.x25, high, low, BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
