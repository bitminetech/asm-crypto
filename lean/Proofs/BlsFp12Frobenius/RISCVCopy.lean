import Proofs.BlsFp12Frobenius.RISCVAddresses
import Proofs.BlsFp12Conjugate.RISCVCopyStep
import Proofs.BlsFp12Conjugate.CopyMemory

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Reg reg_put reg_zero reg_advance reg_write)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion source_word)
open Crypto.BlsFp12Conjugate.RISCV64 (source target copyLoop copy_iteration)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords)

def runCopy (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => runDecoded copyLoop (runCopy s n)

structure CopyEffect (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = copyWords s.mem (target s) (source s) n
  pc : out.pc = (if n = 6 then s.pc + 18#64 else s.pc)
  src : source out = source s + BitVec.ofNat 64 (8 * n)
  dst : target out = target s + BitVec.ofNat 64 (8 * n)
  count : out.reg 7#5 = 6#64 - BitVec.ofNat 64 n
  stack : out.reg 2#5 = s.reg 2#5
  dstSaved : out.reg 9#5 = s.reg 9#5
  srcSaved : out.reg 18#5 = s.reg 18#5
  loopSaved : ∀ r, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 6#5 ∨ r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r

@[local simp] private theorem reg_projection (s : CPU) (pc : BitVec 64) (m : Arm64.Memory) (r : Reg) :
    (CPU.mk pc s.regs m).reg r = s.reg r := rfl

@[local simp] private theorem reg_after_put (s : CPU) (pc : BitVec 64) (m : Arm64.Memory)
    (w r : Reg) (v : BitVec 64) : (CPU.mk pc (s.put w v).regs m).reg r = (s.put w v).reg r := rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem copy_loop_regs (s : CPU) (r : Reg) (supported : r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 6#5 ∨ r = 3#5 ∨ r = 4#5) :
    (runDecoded copyLoop s).reg r = s.reg r := by
  have zero : s.reg 0#5 = 0#64 := rfl
  have test : s.reg 7#5 + 18446744073709551615#64 = 0#64 ↔ s.reg 7#5 = 1#64 := by
    generalize s.reg 7#5 = value
    bv_omega
  rcases supported with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    by_cases last : s.reg 7#5 = 1#64 <;>
    simp (config := {decide := true}) [source, target, copyLoop, runDecoded,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken, reg_put, zero, BitVec.sub_eq_add_neg, BitVec.add_assoc, test, last]

private theorem last_word (n : Nat) (fit : n < 6) :
    (6#64 - BitVec.ofNat 64 n = 1#64) ↔ n + 1 = 6 := by
  constructor
  · intro h
    have word : 6#64 = BitVec.ofNat 64 (n + 1) := by
      rw [BitVec.ofNat_add]
      have restore := BitVec.sub_add_cancel (6#64) (BitVec.ofNat 64 n)
      rw [h, BitVec.add_comm] at restore
      exact restore.symm
    have values := congrArg BitVec.toNat word
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)] at values
    omega
  · intro h
    have : n = 5 := by omega
    subst n
    decide

set_option maxRecDepth 10000 in
theorem copy_prefix_effect (s : CPU) (initial : s.reg 7#5 = 6#64)
    (d : (copiedRegion (target s) 6).Valid) (r : (copiedRegion (source s) 6).Valid)
    (shares : target s = source s ∨ (copiedRegion (target s) 6).Disjoint (copiedRegion (source s) 6))
    (n : Nat) (fits : n ≤ 6) : CopyEffect s (runCopy s n) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, by simp [runCopy], by simp [runCopy], by simpa using initial, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := runCopy s n
    obtain ⟨mem, src, dst, counter, pc, stack, savedDst, savedSrc⟩ := copy_iteration mid
    have stepCount : n < 6 := by omega
    change CopyEffect s (runDecoded copyLoop mid) (n + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, stack.trans earlier.stack,
      savedDst.trans earlier.dstSaved, savedSrc.trans earlier.srcSaved,
      fun r hr => (copy_loop_regs mid r hr).trans (earlier.loopSaved r hr)⟩
    · rw [mem, earlier.dst, earlier.src, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) stepCount]
      rfl
    · rw [pc, earlier.pc, if_neg (by omega : n ≠ 6), earlier.count]
      by_cases last : n + 1 = 6
      · simp only [if_pos last, if_pos ((last_word _ stepCount).mpr last)]
      · simp only [if_neg last, if_neg (mt (last_word _ stepCount).mp last)]
    · rw [src, earlier.src, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, earlier.dst, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [counter, earlier.count, BitVec.sub_sub, BitVec.ofNat_add]

end Crypto.BlsFp12Frobenius.RISCV64
