import Proofs.KzgG1Fft.ARMOperations
import Proofs.KzgG1Fft.Index
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Kzg.G1Fft.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def IndexResult (s t : State) (lo hi root : BitVec 64) :=
  t.status = s.status ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.pc = s.pc + 32#64 ∧
  t.readReg64 .x26 = lo ∧ t.readReg64 .x27 = hi ∧ t.readReg64 .x0 = s.readReg64 .x21 + (root <<< 5) ∧
  t.readReg64 .x1 = s.readReg64 .x22 + 288#64 ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧
  t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧
  t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧
  t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25 ∧
  t.readReg64 .x28 = s.readReg64 .x28 ∧
  t.readReg64 .x29 = s.readReg64 .x29 ∧
  t.readReg64 .x30 = s.readReg64 .x30

theorem indices_effect (s : State) :
    let h := s.readReg64 .x23
    let offset := s.readReg64 .x25 &&& (h - 1#64)
    let l := s.readReg64 .x25 + s.readReg64 .x25 - offset
    IndexResult s (runDecoded indices s) l (l+h) (s.readReg64 .x24 * offset) := by
  have dec (x : BitVec 64) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := addWithCarry64_sub x 1#64
  simp (config := {decide := true}) [dec,IndexResult,indices_bytes,indicesOps,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,addWithCarry64_sub,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]

theorem indices_correct (s : State) (c : Cursor) {k : Nat} (hc : c.Valid k) (hk : k < 59)
    (depth : s.readReg64 .x23 = Cursor.word c.half) (pos : s.readReg64 .x25 = Cursor.word c.j)
    (factor : s.readReg64 .x24 = Cursor.word c.m) :
    IndexResult s (runDecoded indices s) (Cursor.word c.lo)
      (Cursor.word c.hi) (Cursor.word c.root) := by
  have a := indices_effect s
  dsimp only at a
  rw [depth,pos,factor,hc.lower hk,c.upper,hc.factor hk] at a
  exact a

#print axioms indices_correct
end Crypto.Kzg.G1Fft.ARM64
