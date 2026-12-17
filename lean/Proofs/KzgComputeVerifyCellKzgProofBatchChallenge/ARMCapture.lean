import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCapacity
import Proofs.KzgComputeChallenge.ARMEntry

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code saveCode)
open Crypto.Poly1305.ARM64 (run_append)

def capture := (enterOps.drop 7).take 10

theorem entry_split : enter ++ capacity =
    saveCode 96 ++ (capture ++ (enter.drop 17 ++ capacity)) := by
  rw [enter_bytes]
  rfl

theorem entry_run (s : State) (save : SaveGrants s) :
    runDecoded (enter ++ capacity) s = guardRun (runDecoded capture (enteredState s 96)) := by
  rw [entry_split, run_append, enter_code s 96 save.aligned save.saveAligned save.writes, run_append]
  rfl

structure Captured (s u : State) : Prop where
  pc : u.pc = s.pc + 40#64
  stack : u.sp = s.sp
  memory : u.mem = s.mem
  status : u.status = s.status
  x18 : u.readReg64 .x18 = s.readReg64 .x18
  commitments : u.readReg64 .x19 = s.readReg64 .x0
  commitmentIndices : u.readReg64 .x20 = s.readReg64 .x1
  cellIndices : u.readReg64 .x21 = s.readReg64 .x2
  cells : u.readReg64 .x22 = s.readReg64 .x3
  proofs : u.readReg64 .x23 = s.readReg64 .x4
  dest : u.readReg64 .x24 = s.readReg64 .x5
  result : u.readReg64 .x25 = s.readReg64 .x6
  m : u.readReg64 .x26 = s.mem.read64 (s.readReg64 .x0 + 16#64)
  n : u.readReg64 .x27 = s.mem.read64 (s.readReg64 .x1 + 16#64)
  counts : u.readReg64 .x9 = u.readReg64 .x26 + u.readReg64 .x27

theorem capture_effect (s : State)
    (first : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true) :
    Captured s (runDecoded capture s) := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at first second
  constructor <;> simp (config := {decide := true}) [capture,enterOps,runDecoded,execInstWithSvc,
    execLogicalShift,evalLogical,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc,first,second]

#print axioms entry_run
#print axioms capture_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
