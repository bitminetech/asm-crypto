import Models.X25519LadderImage
import Proofs.Ed25519Freeze.ARM64Fold
import Proofs.Poly1305.ARM64Init

namespace Crypto.X25519.Ladder.ARM64

open Arm64 (Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word Words addLimbs)
open Crypto.Ed25519.Freeze (reduceWords foldWords addSmall clearHigh clearTop topBit)
open Crypto.Ed25519.Freeze.ARM64 (outputWords)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

def fold : List Instr :=
  Crypto.Ed25519.Freeze.ARM64.fold.take 2 ++ [.moveWide .W64 .MOVZ .x14 19#16 0] ++
    Crypto.Ed25519.Freeze.ARM64.fold.drop 2

def addOffset : List Instr :=
  [.addSubImm .W64 .ADDS .x13 .x9 19 false,
   .addSubCarry .W64 .ADDS .x14 .x10 .xzr,
   .addSubCarry .W64 .ADDS .x15 .x11 .xzr,
   .addSubCarry .W64 .ADD .x16 .x12 .xzr]

def select : List Instr :=
  [.logicalImm .W64 .ANDS .xzr .x16 0x8000000000000000#64,
   .logicalImm .W64 .AND .x16 .x16 0x7fffffffffffffff#64,
   .condSelect .W64 .CSEL .x9 .x13 .x9 .NE,
   .condSelect .W64 .CSEL .x10 .x14 .x10 .NE,
   .condSelect .W64 .CSEL .x11 .x15 .x11 .NE,
   .condSelect .W64 .CSEL .x12 .x16 .x12 .NE]

def offsetWords (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x13, s.readReg64 .x14, s.readReg64 .x15, s.readReg64 .x16⟩

def reduction : List Instr := fold ++ fold ++ addOffset ++ select

theorem reduction_decodes :
    ((instructions.drop 139).take 26).mapM Crypto.Keccak256.ARM64.decodeChunk = some reduction := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem fold_effect (s : Arm64.State) : outputWords (runDecoded fold s) = foldWords (outputWords s) := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [fold, Crypto.Ed25519.Freeze.ARM64.fold, runDecoded,
    Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield, Arm64.execLogicalImm, Arm64.evalLogical,
    Arm64.execMoveWide, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
    Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, outputWords, foldWords, clearHigh,
    clearTop, topBit, addSmall, addLimbs, result, carry, Arm64.shiftVal, Arm64.shift64, BitVec.mul_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem addOffset_effect (s : Arm64.State) :
    let out := runDecoded addOffset s
    offsetWords out = addSmall (outputWords s) 19 ∧ outputWords out = outputWords s := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [addOffset, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, outputWords, offsetWords,
    addSmall, addLimbs, result, carry]

private theorem top_test (w : Word) :
    ((w &&& 0x8000000000000000#64) ≠ 0) ↔ topBit w = 1 := by
  have highMask : w &&& 0x8000000000000000#64 = (w >>> (63 : Nat)) <<< (63 : Nat) := by bv_kernel
  rw [highMask]
  change ¬((w >>> (63 : Nat)) <<< (63 : Nat) = 0#64) ↔ topBit w = 1
  simp only [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, topBit]
  change ¬(w.toNat / 2 ^ 63 * 2 ^ 63 % 2 ^ 64 = 0) ↔ w.toNat / 2 ^ 63 = 1
  have bound := w.isLt
  omega

private theorem pstate_gpr (s : Arm64.State) (r : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr r) v).pstate = s.pstate := by
  cases s
  simp [Arm64.State.writeReg64]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem select_effect (s : Arm64.State) : outputWords (runDecoded select s) =
    if topBit (offsetWords s).high = 1 then clearHigh (offsetWords s) else outputWords s := by
  simp (config := {decide := true}) [select, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalImm, Arm64.execCondSelect, Arm64.evalLogical, Arm64.ConditionHolds,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
    Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16,
    outputWords, offsetWords, clearHigh, clearTop, pstate_gpr]
  by_cases high : topBit (s.readReg64 .x16) = 1
  · have test := (top_test (s.readReg64 .x16)).2 high
    simp_all [Arm64.Reg.x16]
  · have test : s.readReg64 .x16 &&& 0x8000000000000000#64 = 0 := by
      by_contra h
      exact high ((top_test (s.readReg64 .x16)).1 h)
    simp_all [Arm64.Reg.x16]

theorem reduction_effect (s : Arm64.State) :
    outputWords (runDecoded reduction s) = reduceWords (outputWords s) := by
  simp only [reduction, List.append_assoc, Crypto.Poly1305.ARM64.run_append]
  rw [select_effect, (addOffset_effect _).1, (addOffset_effect _).2, fold_effect, fold_effect, reduceWords]

end Crypto.X25519.Ladder.ARM64
