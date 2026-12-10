import Proofs.Ed25519ScalarAdd.RISCVCode
import Proofs.ModularAdd.RISCVArithmetic

namespace Crypto.Ed25519.ScalarAdd.RISCV64

open Crypto.P256.ModAdd Crypto.P256.ModAdd.RISCV64

open Crypto.RISCV64 (CPU Memory)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Poly1305 (addWord addWord_add)
open Crypto.Poly1305.RISCV64 (carry_bit_right)

def execute (ops : List Op) (s : CPU) : CPU :=
  ops.foldl (fun state op => op.step state) s

def readLimbs (m : Memory) (p : Word) : Words :=
  ⟨m.read64 p, m.read64 (p + 8#64), m.read64 (p + 16#64), m.read64 (p + 24#64)⟩

def accumulated (s : CPU) : Words :=
  ⟨s.reg 5#5, s.reg 6#5, s.reg 7#5, s.reg 28#5⟩

def reduced (s : CPU) : Words :=
  ⟨s.reg 14#5, s.reg 15#5, s.reg 16#5, s.reg 17#5⟩

private theorem carry_regs (a b : Word) (input : Bool) :
    (if (a + b + flagWord input).toNat < (flagWord input).toNat then 1#64 else 0#64) |||
      (if (a + b).toNat < b.toNat then 1#64 else 0#64) =
      flagWord (addWord a b input).2 := by
  rw [BitVec.or_comm]
  exact (add_sltu a b input).2

theorem add_regs (a b : Word) (input : Bool) :
    a + b + flagWord input = (addWord a b input).1 := (add_sltu a b input).1

theorem initial_carry (a b : Word) :
    (if (a + b).toNat < b.toNat then 1#64 else 0#64) = flagWord (addWord a b false).2 :=
  carry_bit_right a b

theorem carry_after_add (a b : Word) (input : Bool) :
    (if (addWord a b input).1.toNat < (flagWord input).toNat then 1#64 else 0#64) |||
      flagWord (addWord a b false).2 = flagWord (addWord a b input).2 := by
  rw [← add_regs, ← initial_carry]
  exact carry_regs a b input

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
theorem add_effect (s : CPU) :
    let sum := addLimbs (readLimbs s.mem (s.reg 10#5)) (readLimbs s.mem (s.reg 11#5))
    let out := execute addCode s
    accumulated out = sum.1 ∧ out.reg 30#5 = flagWord sum.2 ∧ out.mem = s.mem ∧
      out.reg 13#5 = s.reg 13#5 ∧ out.reg 12#5 = s.reg 12#5 ∧
      out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [addCode, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, readLimbs, addLimbs,
    -BitVec.toNat_add, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [initial_carry, carry_after_add, add_regs, addWord_add, true_and]

theorem single_borrow (a b : Word) :
    (if a.toNat < b.toNat then 1#64 else 0#64) = flagWord (subWord a b false).2 := by
  have first := subWord_value a b false
  have fits := (subWord a b false).1.isLt
  cases h : (subWord a b false).2
  · simp only [h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at first
    simp [h, flagWord, show ¬a.toNat < b.toNat by omega]
  · simp only [h, Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.add_zero, B] at first
    simp [h, flagWord, show a.toNat < b.toNat by omega]

theorem sub_lo (a b : Word) : a - b = (subWord a b false).1 := by
  simpa only [show flagWord false = 0#64 from rfl, BitVec.sub_zero] using (sub_sltu a b false).1

private theorem sub_regs (a b : Word) (input : Bool) :
    a - b - flagWord input = (subWord a b input).1 := (sub_sltu a b input).1

private theorem sub_both_flags (a b : Word) (input : Bool) :
    (if a.toNat < b.toNat then 1#64 else 0#64) |||
      (if (a - b).toNat < (flagWord input).toNat then 1#64 else 0#64) =
      flagWord (subWord a b input).2 := (sub_sltu a b input).2

theorem repeated_sub (a b : Word) (input : Bool) :
    (subWord (subWord a b false).1 (flagWord input) false).1 = (subWord a b input).1 := by
  rw [← sub_lo, ← sub_lo]
  exact sub_regs a b input

theorem borrow_after_sub (a b : Word) (input : Bool) :
    flagWord (subWord a b false).2 |||
      flagWord (subWord (subWord a b false).1 (flagWord input) false).2 =
      flagWord (subWord a b input).2 := by
  rw [← single_borrow, ← single_borrow, ← sub_lo]
  exact sub_both_flags a b input

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
theorem subtract_effect (s : CPU) :
    let diff := subLimbs (accumulated s) (readLimbs s.mem (s.reg 12#5))
    let out := execute subtractCode s
    reduced out = diff.1 ∧ out.reg 31#5 = flagWord diff.2 ∧ accumulated out = accumulated s ∧
      out.mem = s.mem ∧ out.reg 30#5 = s.reg 30#5 ∧ out.reg 13#5 = s.reg 13#5 ∧
      out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [subtractCode, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, reduced, readLimbs, subLimbs,
    -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, repeated_sub, borrow_after_sub, true_and]

private theorem select_lane (a b : Word) (carry borrow : Bool) :
    a ^^^ ((a ^^^ b) &&& ((if carry.toNat < borrow.toNat then 1#64 else 0#64) + (-1#64))) =
      (if carry.toNat < borrow.toNat then a else b) := by
  have mask : (if carry.toNat < borrow.toNat then 1#64 else 0#64) + (-1#64) =
      flagWord (decide (carry.toNat < borrow.toNat)) - 1#64 := by
    cases carry <;> cases borrow <;> decide
  rw [mask, select_mask]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
theorem select_effect (s : CPU) (carry borrow : Bool)
    (carryReg : s.reg 30#5 = flagWord carry) (borrowReg : s.reg 31#5 = flagWord borrow) :
    let out := execute selectCode s
    accumulated out = (if carry.toNat < borrow.toNat then accumulated s else reduced s) ∧
      out.mem = s.mem ∧ out.reg 13#5 = s.reg 13#5 ∧ out.reg 1#5 = s.reg 1#5 ∧
      out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [selectCode, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, accumulated, reduced, carryReg, borrowReg, select_lane]
  have mask (a : Word) : a &&& 18446744073709551615#64 = a := by bv_kernel
  have cancel (a b : Word) : a ^^^ (b ^^^ a) = b := by
    rw [BitVec.xor_comm b a, ← BitVec.xor_assoc]
    simp
  split <;> simp_all [mask, cancel]

def wordAt (w : Words) : Nat → Word
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

def writeLimbs (m : Memory) (base : Word) (w : Words) : Memory :=
  Crypto.HMACSHA256.ARM64.writeWords m base (wordAt w) 4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
theorem finish_effect (s : CPU) :
    let out := execute finishCode s
    out.mem = writeLimbs s.mem (s.reg 13#5) (accumulated s) ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 0 ∧ out.pc = s.reg 1#5 &&& 18446744073709551614#64 := by
  simp (config := {decide := true}) [finishCode, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, accumulated,
    writeLimbs, Crypto.HMACSHA256.ARM64.writeWords, wordAt]
  simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

end Crypto.Ed25519.ScalarAdd.RISCV64
