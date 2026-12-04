import Proofs.BlsFpSub.RISCVCode
import Proofs.BlsFpSub.WordBridge
import Proofs.ModularAdd.RISCVEffects

namespace Crypto.BlsFpSub.RISCV64

open Crypto.RISCV64 (CPU Memory)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 ( flagWord single_borrow sub_lo repeated_sub borrow_after_sub
  initial_carry carry_after_add add_regs)
open Crypto.Poly1305 (addWord_add)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.X25519.Add.RISCV64 (scalar)

def execute (ops : List Op) (s : CPU) : CPU :=
  ops.foldl (fun state op => op.step state) s

def accumulated (s : CPU) : Words :=
  ⟨s.reg 13#5, s.reg 14#5, s.reg 15#5, s.reg 16#5, s.reg 17#5, s.reg 5#5⟩

def readLimbs (memory : Memory) (base : Word) : Words :=
  ⟨memory.read64 base, memory.read64 (base + 8), memory.read64 (base + 16),
    memory.read64 (base + 24), memory.read64 (base + 32), memory.read64 (base + 40)⟩

def constantAddr (base : Word) : Word := base + BitVec.ofNat 64 riscvModulusOffset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
theorem difference_effect (s : CPU) :
    let diff := subLimbs (readLimbs s.mem (s.reg 11#5)) (readLimbs s.mem (s.reg 12#5))
    let out := execute difference s
    accumulated out = diff.1 ∧ out.reg 7#5 = flagWord diff.2 ∧ out.mem = s.mem ∧
      out.pc = s.pc + 164 ∧ out.reg 10#5 = s.reg 10#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have zero : s.reg 0#5 = flagWord false := rfl
  simp (config := {decide := true}) [difference, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, readLimbs, subLimbs,
    zero, ← subWord_agrees, BitVec.add_assoc, -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, repeated_sub, borrow_after_sub, true_and]

set_option maxRecDepth 8192 in
theorem locate_effect (s : CPU) (borrow : Bool) (flag : s.reg 7#5 = flagWord borrow) :
    let out := execute locate s
    accumulated out = accumulated s ∧ out.reg 11#5 = s.pc + BitVec.ofNat 64 (riscvModulusOffset - 164) ∧
      out.reg 7#5 = -flagWord borrow ∧ out.reg 29#5 = 0 ∧ out.mem = s.mem ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have zero : s.reg 0#5 = 0#64 := rfl
  simp (config := {decide := true}) [locate, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, accumulated, zero, flag, BitVec.add_assoc, riscvModulusOffset]

private theorem keep_masked (value : Word) (borrow : Bool) :
    value &&& (-flagWord borrow) = if borrow then value else 0#64 := by
  have full : value &&& 18446744073709551615#64 = value := by bv_kernel
  cases borrow
  · simp [flagWord]
  · simpa only [show -flagWord true = 18446744073709551615#64 by decide, if_true] using full

private theorem merged_carry (a b : Word) (input : Bool) :
    flagWord (Crypto.Poly1305.addWord a b false).2 |||
      (if (Crypto.Poly1305.addWord a b input).1.toNat < (flagWord input).toNat then 1#64 else 0#64) =
      flagWord (Crypto.Poly1305.addWord a b input).2 := by
  rw [BitVec.or_comm]
  exact carry_after_add a b input

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
theorem correction_effect (s : CPU) (borrow : Bool) (mask : s.reg 7#5 = -flagWord borrow) (carry : s.reg 29#5 = 0) :
    let m := readLimbs s.mem (s.reg 11#5)
    let out := execute correction s
    accumulated out = (if borrow then (addLimbs (accumulated s) m).1 else accumulated s) ∧
      out.mem = s.mem ∧ out.reg 10#5 = s.reg 10#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  cases borrow <;>
    simp (config := {decide := true}) [correction, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, readLimbs, addLimbs,
      mask, carry, keep_masked, -BitVec.toNat_add, -BitVec.toNat_ofNat, -BitVec.toNat_or, -BitVec.toNat_and]
  all_goals simp only [initial_carry, carry_after_add, merged_carry, add_regs, addWord_add, true_and]

end Crypto.BlsFpSub.RISCV64
