import Proofs.KzgG1Lincomb.ARMExit

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


structure Context where
  entry : State
  n : Nat
  size : Nat

abbrev Context.frame (c : Context) := layoutAt c.entry
abbrev Context.req (c : Context) := request c.entry c.n c.size
abbrev Context.base (c : Context) := c.entry.pc
def captured (c : Context) := runDecoded setup c.entry
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerEnter reserveLocals enter_caller run_append)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
def pointers := setupOps.drop 7
theorem capture_bytes : setup = Crypto.HMACSHA256.ARM64.saveCode 96#64 ++ pointers := by decide +kernel
def entryEvents (c : Context) := decodedEvents setup c.entry

open Crypto.HMACSHA256.ARM64 (enter_code)
set_option maxHeartbeats 10000000

theorem pointer_effect (s : State)
    (count : s.mem.canRead (s.readReg64 .x2) 8 = true) (work : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    let t := runDecoded pointers s
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.mem.read64 (s.readReg64 .x3) < 37160#64 + (s.mem.read64 (s.readReg64 .x2) <<< 5) then 508#64 else 48#64) ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x4 ∧
    t.readReg64 .x20 = s.readReg64 .x0 ∧
    t.readReg64 .x21 = s.mem.read64 (s.readReg64 .x2) ∧
    t.readReg64 .x22 = s.readReg64 .x3 + 8#64 ∧
    t.readReg64 .x23 = s.readReg64 .x3 + (8#64 + (s.mem.read64 (s.readReg64 .x2) <<< 5)) ∧
    t.readReg64 .x1 = s.readReg64 .x1 ∧
    t.readReg64 .x0 = 1#64 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x2,Reg.x3] at count work
  simp (config := {decide := true}) [pointers,setupOps,runDecoded,execInstWithSvc,execLdr,Memory.readSized,MemWidth.bytes,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,Reg.x2,Reg.x3,count,work,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

#print axioms pointer_effect
end Crypto.Kzg.G1Lincomb.ARM64
