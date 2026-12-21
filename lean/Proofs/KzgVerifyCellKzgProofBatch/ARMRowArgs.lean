import Proofs.KzgVerifyCellKzgProofBatch.ARMRowOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)

def Readable (r : Rows) (s : State) :=
  s.spAligned = true ∧ match r with
    | .commitments => s.mem.canRead (s.sp + 88#64) 8 = true ∧ s.mem.canRead (s.sp + 16#64) 8 = true
    | .cells => s.mem.canRead (s.sp + 32#64) 8 = true
    | .proofs => s.mem.canRead (s.sp + 24#64) 8 = true

def input (s : State) : Rows → BitVec 64
  | .commitments => s.readReg64 .x27 * 48#64 + s.readReg64 .x20
  | .cells => s.readReg64 .x22 + (s.readReg64 .x27 <<< 11)
  | .proofs => s.readReg64 .x27 * 48#64 + s.readReg64 .x23

def output (s : State) : Rows → BitVec 64
  | .commitments => s.mem.read64 (s.sp + 88#64) * 144#64 + s.mem.read64 (s.sp + 16#64)
  | .cells => s.mem.read64 (s.sp + 32#64) + (s.readReg64 .x27 <<< 11)
  | .proofs => s.readReg64 .x27 * 144#64 + s.mem.read64 (s.sp + 24#64)

def argumentSize : Rows → BitVec 64
  | .commitments => 28
  | .cells => 16
  | .proofs => 20

theorem arguments (r : Rows) (s : State) (access : Readable r s) :
    let t := runDecoded (args r) s
    t.readReg64 .x0 = input s r ∧
    t.readReg64 .x1 = (if r = .cells then s.pc + 3000#64 else output s r) ∧
    (r = .cells → t.readReg64 .x2 = output s r) ∧
    t.pc = s.pc + argumentSize r ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    (r = .commitments → t.readReg64 .x28 = input s r) := by
  obtain ⟨align,read⟩ := access
  simp [State.spAligned] at align
  cases r
  case' commitments => obtain ⟨a,b⟩ := read
  all_goals
    simp (config := {decide := true}) [*,args,input,output,argumentSize,move,runDecoded,execInstWithSvc,
      execAddSubShift,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,
      execDataProc3,execMoveWide,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg,State.readReg64,
      State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,State.spAligned]

  all_goals simp [BitVec.add_comm]

#print axioms arguments
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
