import Proofs.KzgFk20.ARMOperations
import Proofs.KzgFk20.Headers

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported

theorem linearArgs_effect (s : State)
    (can : s.mem.canWrite (s.readReg64 .x21 + 548864#64) 8 = true)
    (more : s.mem.canWrite (s.readReg64 .x21 + 548872#64) 8 = true) :
    let u := runDecoded linearArgs s
    u.readReg64 .x0 = s.readReg64 .x19 + 589824#64 ∧
    u.readReg64 .x1 = s.readReg64 .x20 + (s.readReg64 .x25 <<< 11) ∧
    u.readReg64 .x2 = s.readReg64 .x21 + 548864#64 ∧
    u.readReg64 .x3 = s.readReg64 .x21 + 548872#64 ∧
    u.readReg64 .x4 = s.readReg64 .x24 + (s.readReg64 .x25 - 1#64) * 144#64 ∧
    u.pc = s.pc + 72#64 ∧
    u.mem = (s.mem.write64 (s.readReg64 .x21 + 548864#64) (4096#64 - (s.readReg64 .x25 <<< 6))).write64 (s.readReg64 .x21 + 548872#64) (37160#64 + ((4096#64 - (s.readReg64 .x25 <<< 6)) <<< 5)) ∧
    u.sp = s.sp ∧
    u.status = s.status ∧
    u.readReg64 .x19 = s.readReg64 .x19 ∧
    u.readReg64 .x20 = s.readReg64 .x20 ∧
    u.readReg64 .x21 = s.readReg64 .x21 ∧
    u.readReg64 .x22 = s.readReg64 .x22 ∧
    u.readReg64 .x23 = s.readReg64 .x23 ∧
    u.readReg64 .x24 = s.readReg64 .x24 ∧
    u.readReg64 .x25 = s.readReg64 .x25 := by
  have dec (x : BitVec 64) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := addWithCarry64_sub x 1#64
  rw [linearArgs_bytes]
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x21,Reg.x2] at can more
  simp (config := {decide := true,maxSteps := 1000000}) [linearArgsOps,runDecoded,execInstWithSvc,execLogicalShift,execAddSubShift,
    addWithCarry64_add,execAddSubImm,evalAddSub,evalLogical,shiftVal,shift64,
    execDataProc3,dec,addWithCarry64_sub,execMoveWide,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.setMem,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,
    Reg.x10,Reg.x19,Reg.x21,Reg.x23,Reg.x24,Reg.xzr,BitVec.add_assoc,can,more]
  all_goals rfl

end Crypto.Kzg.Fk20.ARM64
