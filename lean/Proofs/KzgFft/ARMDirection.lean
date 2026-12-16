import Proofs.KzgFft.ARMIndices

namespace Crypto.Kzg.Fft.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

def adjust (inv : Bool) := direction ++ if inv then invertIndex else []

def Adjusted (s t : State) (root : BitVec 64) :=
  t.status = s.status ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
  t.readReg64 .x12 = root ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧
  t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧
  t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧
  t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25 ∧
  t.readReg64 .x26 = s.readReg64 .x26 ∧
  t.readReg64 .x27 = s.readReg64 .x27 ∧
  t.readReg64 .x28 = s.readReg64 .x28 ∧
  t.readReg64 .x29 = s.readReg64 .x29 ∧
  t.readReg64 .x30 = s.readReg64 .x30

theorem adjust_effect (s : State) (inv : Bool)
    (flag : s.readReg64 .x22 = if inv then 1#64 else 0#64) :
    Adjusted s (runDecoded (adjust inv) s)
      (if inv then (s.readReg64 .x20 - s.readReg64 .x12) &&& (s.readReg64 .x20 - 1#64) else s.readReg64 .x12) := by
  have dec (x : BitVec 64) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 :=
    addWithCarry64_sub x 1#64
  cases inv <;> simp (config := {decide := true}) [State.readReg64,RegFile.read] at flag <;>
    simp (config := {decide := true}) [Adjusted,adjust,direction_bytes,directionOps,invertIndex_bytes,
      invertIndexOps,runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,
      evalLogical,evalAddSub,dec,addWithCarry64_sub,shiftVal,shift64,State.readReg,State.writeReg,
      State.readReg64,State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,
      BitVec.add_assoc,flag]

theorem adjust_correct (s : State) (inv : Bool) (k i : Nat) (hk : k < 64) (hi : i < 2^k)
    (flag : s.readReg64 .x22 = if inv then 1#64 else 0#64)
    (size : s.readReg64 .x20 = BitVec.ofNat 64 (2^k)) (atRoot : s.readReg64 .x12 = BitVec.ofNat 64 i) :
    Adjusted s (runDecoded (adjust inv) s) (BitVec.ofNat 64 (rootIndex (2^k) i inv)) := by
  have h := adjust_effect s inv flag
  rw [size,atRoot,inverse_word hk hi] at h
  cases inv <;> exact h

#print axioms adjust_correct
end Crypto.Kzg.Fft.ARM64
