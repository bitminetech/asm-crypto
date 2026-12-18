import Proofs.BlsSimpleSwu.RISCVCheckedFragments
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.AES128CTR.RISCV64Transpose

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)

def body (point : Bool) := if point then copyPointBody else copyXBody
def setup (point : Bool) := if point then copyPointSetup else copyXSetup
def words (point : Bool) : Nat := if point then 24 else 12

theorem body_shape (point : Bool) : body point =
    [insn (.load .double 28 (if point then 10 else 29) 0) 4, insn (.store .double 28 30 0) 4,
     insn (.addi (if point then 10 else 29) (if point then 10 else 29) 8) 2,
     insn (.addi 30 30 8) 2, insn (.addi 7 7 (-1#64)) 2, insn (.branch .ne 7 0 (-14#64)) 4] := by
  cases point <;> decide +kernel

theorem setup_shape (point : Bool) : setup point =
    if point then [insn (.addi 10 2 480) 2, insn (.add 30 0 9) 2, insn (.addi 7 0 24) 2]
    else [insn (.addi 29 2 288) 4, insn (.addi 30 2 480) 4, insn (.addi 7 0 12) 2] := by
  cases point <;> decide +kernel

def source (point : Bool) (s : CPU) := s.reg (if point then 10#5 else 29#5)
def target (s : CPU) := s.reg 30#5

@[local simp] private theorem reg_projection (s : CPU) (pc : BitVec 64) (m : Arm64.Memory) (r : BitVec 5) :
    (CPU.mk pc s.regs m).reg r = s.reg r := rfl

@[local simp] private theorem reg_after_put (s : CPU) (pc : BitVec 64) (m : Arm64.Memory)
    (w r : BitVec 5) (v : BitVec 64) : (CPU.mk pc (s.put w v).regs m).reg r = (s.put w v).reg r := rfl

set_option maxRecDepth 9000 in
theorem copy_iteration (point : Bool) (s : CPU) :
    let out := runDecoded (body point) s
    out.mem = s.mem.write64 (target s) (s.mem.read64 (source point s)) ∧
    source point out = source point s + 8#64 ∧ target out = target s + 8#64 ∧
    out.reg 7#5 = s.reg 7#5 - 1#64 ∧
    out.pc = (if s.reg 7#5 = 1#64 then s.pc + 18#64 else s.pc) ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧ out.reg 18#5 = s.reg 18#5 ∧ out.reg 19#5 = s.reg 19#5 := by
  have test : s.reg 7#5 + 18446744073709551615#64 = 0#64 ↔ s.reg 7#5 = 1#64 := by
    generalize s.reg 7#5 = value
    bv_omega
  rw [body_shape]
  cases point <;> by_cases last : s.reg 7#5 = 1#64 <;>
  simp (config := {decide := true}) [source, target, insn, runDecoded,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken, Crypto.RISCV64.reg_put,
    BitVec.sub_eq_add_neg, BitVec.add_assoc, test, last, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]



def runCopy (point : Bool) (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => runDecoded (body point) (runCopy point s n)

structure CopyEffect (point : Bool) (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = copyWords s.mem (target s) (source point s) n
  pc : out.pc = (if n = (words point) then s.pc + 18#64 else s.pc)
  src : source point out = source point s + BitVec.ofNat 64 (8 * n)
  dst : target out = target s + BitVec.ofNat 64 (8 * n)
  count : out.reg 7#5 = BitVec.ofNat 64 (words point) - BitVec.ofNat 64 n
  stack : out.reg 2#5 = s.reg 2#5
  dstSaved : out.reg 9#5 = s.reg 9#5
  table : out.reg 19#5 = s.reg 19#5
  srcSaved : out.reg 18#5 = s.reg 18#5

private theorem last_word (point : Bool) (n : Nat) (fit : n < words point) :
    (BitVec.ofNat 64 (words point) - BitVec.ofNat 64 n = 1#64) ↔ n + 1 = words point := by
  have bound : words point ≤ 24 := by cases point <;> decide
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm, ← BitVec.ofNat_add]
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : words point < 2^64),
      Nat.mod_eq_of_lt (by omega : n + 1 < 2^64)] at h'
    exact h'.symm
  · intro h
    rw [h]

set_option maxRecDepth 10000 in
theorem copy_effect (point : Bool) (s : CPU) (initial : s.reg 7#5 = BitVec.ofNat 64 (words point))
    (d : (copiedRegion (target s) (words point)).Valid) (r : (copiedRegion (source point s) (words point)).Valid)
    (shares : target s = source point s ∨ (copiedRegion (target s) (words point)).Disjoint (copiedRegion (source point s) (words point)))
    (n : Nat) (fits : n ≤ (words point)) : CopyEffect point s (runCopy point s n) n := by
  induction n with
  | zero => exact ⟨rfl, by cases point <;> rfl, by simp [runCopy], by simp [runCopy], by simpa using initial, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := runCopy point s n
    obtain ⟨mem, src, dst, counter, pc, stack, savedDst, savedSrc, table⟩ := copy_iteration point mid
    have stepCount : n < (words point) := by omega
    change CopyEffect point s (runDecoded (body point) mid) (n + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, stack.trans earlier.stack,
      savedDst.trans earlier.dstSaved, table.trans earlier.table, savedSrc.trans earlier.srcSaved⟩
    · rw [mem, earlier.dst, earlier.src, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) stepCount]
      rfl
    · rw [pc, earlier.pc, if_neg (by omega : n ≠ (words point)), earlier.count]
      by_cases last : n + 1 = (words point)
      · simp only [if_pos last, if_pos ((last_word point _ stepCount).mpr last)]
      · simp only [if_neg last, if_neg (mt (last_word point _ stepCount).mp last)]
    · rw [src, earlier.src, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, earlier.dst, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [counter, earlier.count, BitVec.sub_sub, BitVec.ofNat_add]

#print axioms body_shape
#print axioms setup_shape
#print axioms copy_iteration
#print axioms copy_effect

end Crypto.BlsSimpleSwu.RISCV64
