import Proofs.KzgFft.ARMOperations
import Proofs.KzgFft.Index
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Kzg.Fft.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def IndexResult (s t : State) (lo hi root : BitVec 64) :=
  t.status = s.status ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.pc = s.pc + 48#64 ∧
  t.readReg64 .x26 = lo ∧ t.readReg64 .x27 = hi ∧ t.readReg64 .x12 = root ∧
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
    let d := (s.readReg64 .x23).toNat % 64
    let e := (s.readReg64 .x23 + 1#64).toNat % 64
    let h := 1#64 <<< d
    let offset := s.readReg64 .x25 &&& (h - 1#64)
    let l := ((s.readReg64 .x25 >>> d) <<< e) + offset
    IndexResult s (runDecoded indices s) l (l+h) (s.readReg64 .x24 * offset) := by
  have dec (x : BitVec 64) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := addWithCarry64_sub x 1#64
  simp (config := {decide := true}) [dec,IndexResult,indices_bytes,indicesOps,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execDataProc2,execDataProc3,execMoveWide,addWithCarry64_add,addWithCarry64_sub,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]

theorem indices_correct (s : State) (d j m : Nat) (hd : d < 59) (hj : j < 2^64)
    (depth : s.readReg64 .x23 = BitVec.ofNat 64 d) (index : s.readReg64 .x25 = BitVec.ofNat 64 j)
    (factor : s.readReg64 .x24 = BitVec.ofNat 64 m) :
    IndexResult s (runDecoded indices s) (BitVec.ofNat 64 (low (2^d) j))
      (BitVec.ofNat 64 (high (2^d) j)) (BitVec.ofNat 64 (twiddle m (2^d) j)) := by
  have a := indices_effect s
  dsimp only at a
  have inc : BitVec.ofNat 64 d + 1#64 = BitVec.ofNat 64 (d+1) := (BitVec.ofNat_add _ _).symm
  rw [depth,index,factor,inc,
    word_nat (show d < 2^64 by omega),word_nat (show d+1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show d < 64 by omega),Nat.mod_eq_of_lt (show d+1 < 64 by omega),
    low_word hj (by omega),high_word,twiddle_word m hj (by omega)] at a
  exact a

#print axioms indices_correct
end Crypto.Kzg.Fft.ARM64
