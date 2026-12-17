import Proofs.KzgFk20.ARMPrepare
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

set_option maxHeartbeats 12000000
set_option maxRecDepth 32000

theorem linearArgs_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) (work : s.readReg64 .x21 = t.readReg64 .x21)
    (can : s.mem.canWrite (s.readReg64 .x21 + 548864#64) 8 = true)
    (more : s.mem.canWrite (s.readReg64 .x21 + 548872#64) 8 = true)
    (other : t.mem.canWrite (t.readReg64 .x21 + 548864#64) 8 = true)
    (again : t.mem.canWrite (t.readReg64 .x21 + 548872#64) 8 = true) :
    decodedEvents linearArgs s = decodedEvents linearArgs t ∧ (decodedEvents linearArgs s).length = 18 := by
  have dec (x : BitVec 64) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := addWithCarry64_sub x 1#64
  rw [linearArgs_bytes]
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x21,Reg.x2] at can more other again work
  simp (config := {decide := true,maxSteps := 1000000}) [pc,sp,work,other,again,decodedEvents,instructionObservation,dataAccesses,linearArgsOps,runDecoded,execInstWithSvc,execLogicalShift,execAddSubShift,
    addWithCarry64_add,execAddSubImm,evalAddSub,evalLogical,shiftVal,shift64,
    execDataProc3,dec,addWithCarry64_sub,execMoveWide,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.setMem,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,
    Reg.x10,Reg.x19,Reg.x21,Reg.x23,Reg.x24,Reg.xzr,BitVec.add_assoc,can,more]
  all_goals simp_all [BitVec.add_assoc]

end Crypto.Kzg.Fk20.ARM64
