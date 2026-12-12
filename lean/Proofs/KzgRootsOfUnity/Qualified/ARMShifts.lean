import Proofs.KzgRootsOfUnity.Qualified.ARMLinked
import Proofs.KzgRootsOfUnity.Shift
import Proofs.KzgBitReversal.ARM64Effects

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub dataAccesses CPUProjection GlobalTail)
open Crypto.ARM64.Linked (PureOperation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow (limb)
open Crypto.KzgBitReversal.ARM64 (ofNat_countLeadingZeros64)
open Crypto.KzgBitReversal (pow_word_clz)

def afterOrder (s : State) := runDecoded orderCode s

theorem pure_lsl (destination source count : Reg) :
    PureOperation (.dataProc2 .W64 .LSLV destination source count) where
  noAccess := by intro s; simp [dataAccesses]
  keepsMemory := by intro s; cases destination <;> rfl
  projects := by intro s; cases s; cases destination <;> rfl
  keepsPlatform := by intro s; cases s; cases destination <;> rfl

theorem order_count (k : Nat) (positive : 1 ≤ k) (small : k ≤ 32) (s : State)
    (input : s.readReg64 .x20 = BitVec.ofNat 64 (2 ^ k)) :
    (afterOrder s).readReg64 .x9 = BitVec.ofNat 64 k ∧
      (afterOrder s).readReg64 .x10 = -(BitVec.ofNat 64 k) ∧
      (afterOrder s).pc = s.pc + 16#64 ∧ (afterOrder s).mem = s.mem ∧
      (afterOrder s).sp = s.sp ∧ (afterOrder s).status = s.status := by
  have exactCLZ : (BitVec.ofNat 64 (2 ^ k)).clz = BitVec.ofNat 64 (63 - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [pow_word_clz k (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have count : (63#64 : Word) - BitVec.ofNat 64 (63 - k) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (63#64 : Word).toNat = 63 from rfl]
    omega
  have negCount : (0#64 : Word) - BitVec.ofNat 64 k = -(BitVec.ofNat 64 k) := by simp
  have clz : execute (.dataProc1 .W64 .CLZ .x9 .x20) s =
      (s.writeReg64 .x9 (BitVec.ofNat 64 (63 - k))).advancePC := by
    change (s.writeReg64 .x9 (BitVec.ofNat 64 (Arm64.countLeadingZeros (s.readReg64 .x20)))).advancePC = _
    rw [input, ofNat_countLeadingZeros64, exactCLZ]
  have mov (t : State) : execute (Crypto.X25519.Mul.ARM64.movz .x10 63) t = (t.writeReg64 .x10 63#64).advancePC := rfl
  have sub (t : State) : execute (.addSubShift .W64 .SUB .x9 .x10 .x9 .LSL 0) t =
      (t.writeReg64 .x9 (t.readReg64 .x10 - t.readReg64 .x9)).advancePC := by
    simp [execute, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, addWithCarry64_sub, State.readReg64, State.writeReg64, State.readReg, State.writeReg]
  have neg (t : State) : execute (.addSubShift .W64 .SUB .x10 .xzr .x9 .LSL 0) t =
      (t.writeReg64 .x10 (0#64 - t.readReg64 .x9)).advancePC := by
    simp [execute, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, addWithCarry64_sub, State.readReg64, State.writeReg64, State.readReg, State.writeReg, Reg.xzr]
  change let t := execute (.dataProc1 .W64 .CLZ .x9 .x20) s
         let u := execute (Crypto.X25519.Mul.ARM64.movz .x10 63) t
         let v := execute (.addSubShift .W64 .SUB .x9 .x10 .x9 .LSL 0) u
         let w := execute (.addSubShift .W64 .SUB .x10 .xzr .x9 .LSL 0) v
         w.readReg64 .x9 = BitVec.ofNat 64 k ∧ w.readReg64 .x10 = -(BitVec.ofNat 64 k) ∧
           w.pc = s.pc + 16#64 ∧ w.mem = s.mem ∧ w.sp = s.sp ∧ w.status = s.status
  simp only [clz, mov, sub, neg]
  simp (config := {decide := true}) [State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    State.advancePC, RegFile.read, RegFile.write, Reg.x9, Reg.x10, count, negCount, BitVec.add_assoc]

theorem register_shift_counts (k : Nat) (positive : 1 ≤ k) (small : k ≤ 32) :
    (BitVec.ofNat 64 k).toNat % 64 = k ∧
      (-(BitVec.ofNat 64 k)).toNat % 64 = 64 - k := by
  have word : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [word, Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.toNat_neg, word]
    omega

theorem shift_right_exec (s : State) (dst src : Reg) :
    execInstWithSvc noSyscalls (.dataProc2 .W64 .LSRV dst src .x9) s =
      (s.writeReg64 dst (s.readReg64 src >>> ((s.readReg64 .x9).toNat % 64))).advancePC :=
  rfl

theorem shift_left_exec (s : State) (src : Reg) :
    execInstWithSvc noSyscalls (.dataProc2 .W64 .LSLV .x16 src .x10) s =
      (s.writeReg64 .x16 (s.readReg64 src <<< ((s.readReg64 .x10).toNat % 64))).advancePC :=
  rfl

theorem shift_or_exec (s : State) (dst : Reg) :
    execInstWithSvc noSyscalls (.logicalShift .W64 .ORR dst dst .x16 .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 dst ||| s.readReg64 .x16)).advancePC := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64]

abbrev afterExponentShift (s : State) : State := runDecoded exponentShift s

theorem exponent_shift_words (s : State) (k : Nat) (positive : 1 ≤ k) (small : k ≤ 32)
    (count : s.readReg64 .x9 = BitVec.ofNat 64 k)
    (negativeCount : s.readReg64 .x10 = -(BitVec.ofNat 64 k)) :
    (afterExponentShift s).readReg64 .x12 = shiftWindow (s.readReg64 .x12) (s.readReg64 .x13) k ∧
    (afterExponentShift s).readReg64 .x13 = shiftWindow (s.readReg64 .x13) (s.readReg64 .x14) k ∧
    (afterExponentShift s).readReg64 .x14 = shiftWindow (s.readReg64 .x14) (s.readReg64 .x15) k ∧
    (afterExponentShift s).readReg64 .x15 = s.readReg64 .x15 >>> k ∧
    (afterExponentShift s).pc = s.pc + 40#64 ∧
    (afterExponentShift s).sp = s.sp ∧ (afterExponentShift s).mem = s.mem ∧
    (afterExponentShift s).status = s.status := by
  have rightCount : k % 64 = k := Nat.mod_eq_of_lt (by omega)
  have leftCount : (18446744073709551616 - k % 18446744073709551616) % 64 = 64 - k := by omega
  simp only [afterExponentShift, exponentShift, crossShift, List.cons_append, List.nil_append,
    runDecoded, shift_right_exec, shift_left_exec, shift_or_exec]
  simp (config := {decide := true}) [State.readReg64, State.readReg, Reg.x9, Reg.x10, RegFile.read] at count negativeCount
  simp (config := {decide := true}) [State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    State.advancePC, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x12, Reg.x13, Reg.x14,
    Reg.x15, Reg.x16, BitVec.add_assoc, shiftWindow, count, negativeCount,
    rightCount, leftCount]

open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

set_option maxRecDepth 8192 in
theorem exponent_shift_frame (s : State) : RegisterFrame nativeSaved s (afterExponentShift s) := by
  have effects : afterExponentShift s =
      let a := (s.writeReg64 .x12 (s.readReg64 .x12 >>> ((s.readReg64 .x9).toNat % 64))).advancePC
      let b := (a.writeReg64 .x16 (a.readReg64 .x13 <<< ((a.readReg64 .x10).toNat % 64))).advancePC
      let c := (b.writeReg64 .x12 (b.readReg64 .x12 ||| b.readReg64 .x16)).advancePC
      let d := (c.writeReg64 .x13 (c.readReg64 .x13 >>> ((c.readReg64 .x9).toNat % 64))).advancePC
      let e := (d.writeReg64 .x16 (d.readReg64 .x14 <<< ((d.readReg64 .x10).toNat % 64))).advancePC
      let f := (e.writeReg64 .x13 (e.readReg64 .x13 ||| e.readReg64 .x16)).advancePC
      let g := (f.writeReg64 .x14 (f.readReg64 .x14 >>> ((f.readReg64 .x9).toNat % 64))).advancePC
      let h := (g.writeReg64 .x16 (g.readReg64 .x15 <<< ((g.readReg64 .x10).toNat % 64))).advancePC
      let j := (h.writeReg64 .x14 (h.readReg64 .x14 ||| h.readReg64 .x16)).advancePC
      (j.writeReg64 .x15 (j.readReg64 .x15 >>> ((j.readReg64 .x9).toNat % 64))).advancePC := by
    simp only [afterExponentShift, exponentShift, crossShift, List.cons_append, List.nil_append,
      runDecoded, shift_right_exec, shift_left_exec, shift_or_exec]
  rw [effects]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r kept
  have lower : 18 ≤ r.toNat := (of_decide_eq_true kept).1
  have away (n : Nat) (small : n < 18) : r ≠ BitVec.ofNat 5 n := by
    intro same
    rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at lower
    omega
  simp (config := {decide := true}) [State.readReg64, State.writeReg64, State.writeReg,
    State.advancePC, RegFile.read, RegFile.write, Reg.x12, Reg.x13, Reg.x14, Reg.x15, Reg.x16,
    away 12 (by decide), away 13 (by decide), away 14 (by decide), away 15 (by decide), away 16 (by decide)]

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
