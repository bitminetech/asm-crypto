import Proofs.KzgBitReversal.ARM64Effects
import Proofs.KzgCellIndices.ARM64Loop

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded canRead_write64 canWrite_write64)

structure WordAccess (m : Arm64.Memory) (p : Word) : Prop where
  read : m.canRead p 8 = true
  write : m.canWrite p 8 = true

private theorem WordAccess.kept {m : Arm64.Memory} {p : Word} (valid : WordAccess m p)
    (dst value : Word) : WordAccess (m.write64 dst value) p :=
  ⟨canRead_write64 _ _ _ _ _ valid.read, by simpa only [canWrite_write64] using valid.write⟩

private theorem WordAccess.kept_exchange {m : Arm64.Memory} {p : Word} (valid : WordAccess m p)
    (a b : Word) : WordAccess (exchanged m a b) p :=
  (((valid.kept a _).kept (a + 8) _).kept b _).kept (b + 8) _

def grantPairs (s : Arm64.State) (n : Nat) : Prop :=
  ∀ j < 2 * n, WordAccess s.mem (s.readReg64 .x12 + BitVec.ofNat 64 (8 * j)) ∧
    WordAccess s.mem (s.readReg64 .x13 + BitVec.ofNat 64 (8 * j))

def exchangeCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => exchange ++ exchangeCode n

def exchangeMemory : Nat → Arm64.Memory → Word → Word → Arm64.Memory
  | 0, m, _, _ => m
  | n + 1, m, a, b => exchangeMemory n (exchanged m a b) (a + 16) (b + 16)

theorem exchange_memory_preserves_grant {m : Arm64.Memory} {p : Word} (valid : WordAccess m p)
    (n : Nat) (a b : Word) : WordAccess (exchangeMemory n m a b) p := by
  induction n generalizing m a b with
  | zero => exact valid
  | succ n ih => exact ih (valid.kept_exchange a b) (a + 16) (b + 16)

structure Exchanged (s out : Arm64.State) (n : Nat) : Prop where
  memory : out.mem = exchangeMemory n s.mem (s.readReg64 .x12) (s.readReg64 .x13)
  pc : out.pc = s.pc + if n = 0 then 0 else 24
  left : out.readReg64 .x12 = s.readReg64 .x12 + BitVec.ofNat 64 (16 * n)
  right : out.readReg64 .x13 = s.readReg64 .x13 + BitVec.ofNat 64 (16 * n)
  done : out.readReg64 .x14 = 0#64
  running : out.status = s.status
  stack : out.sp = s.sp
  base : out.readReg64 .x0 = s.readReg64 .x0
  length : out.readReg64 .x1 = s.readReg64 .x1
  stride : out.readReg64 .x2 = s.readReg64 .x2
  shift : out.readReg64 .x9 = s.readReg64 .x9
  index : out.readReg64 .x10 = s.readReg64 .x10
  link : out.readReg64 .lr = s.readReg64 .lr

private theorem count_sub (n : Nat) :
    BitVec.ofNat 64 (16 * (n + 1)) - 16#64 = BitVec.ofNat 64 (16 * n) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem count_last (n : Nat) (fits : 16 * (n + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (16 * (n + 1)) = 16#64 ↔ n = 0 := by
  constructor
  · intro equality
    have same := congrArg BitVec.toNat equality
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at same
    omega
  · rintro rfl
    rfl

private theorem extend_addr (p : Word) (j : Nat) :
    p + 16 + BitVec.ofNat 64 (8 * j) = p + BitVec.ofNat 64 (8 * (j + 2)) := by
  rw [Nat.mul_add, BitVec.ofNat_add, Nat.mul_comm 8 2]
  change p + 16#64 + BitVec.ofNat 64 (8 * j) = p + (BitVec.ofNat 64 (8 * j) + 16#64)
  rw [BitVec.add_assoc, BitVec.add_comm (16#64)]

structure PairIteration (s out : Arm64.State) (n : Nat) : Prop where
  pc : out.pc = (if n = 0 then s.pc + 24 else s.pc)
  live : out.status = s.status
  count : out.readReg64 .x14 = BitVec.ofNat 64 (16 * n)
  left : out.readReg64 .x12 = s.readReg64 .x12 + 16
  right : out.readReg64 .x13 = s.readReg64 .x13 + 16
  stack : out.sp = s.sp
  grants : grantPairs out n

theorem pair_iteration (n : Nat) (s : Arm64.State) (fits : 16 * (n + 1) < 2 ^ 64)
    (remaining : s.readReg64 .x14 = BitVec.ofNat 64 (16 * (n + 1))) (grant : grantPairs s (n + 1)) :
    PairIteration s (runDecoded exchange s) n := by
  let next := runDecoded exchange s
  obtain ⟨leftLo, rightLo⟩ := grant 0 (by omega)
  obtain ⟨leftHi, rightHi⟩ := grant 1 (by omega)
  change WordAccess s.mem (s.readReg64 .x12 + 0#64) at leftLo
  change WordAccess s.mem (s.readReg64 .x13 + 0#64) at rightLo
  rw [BitVec.add_zero] at leftLo rightLo
  obtain ⟨memory, left, right, count, running, stack, pc, _, _, _, _, _, _⟩ :=
    exchange_effect s leftLo.read leftHi.read rightLo.read rightHi.read
      leftLo.write leftHi.write rightLo.write rightHi.write
  refine ⟨by simpa only [remaining, count_last n fits] using pc, running,
    count.trans ((congrArg (· - 16#64) remaining).trans (count_sub n)), left, right, stack, ?_⟩
  intro j within
  obtain ⟨a, b⟩ := grant (j + 2) (by omega)
  constructor
  · rw [memory, left, extend_addr]
    exact a.kept_exchange _ _
  · rw [memory, right, extend_addr]
    exact b.kept_exchange _ _

theorem exchange_loop (n : Nat) (s : Arm64.State) (fits : 16 * n < 2 ^ 64)
    (remaining : s.readReg64 .x14 = BitVec.ofNat 64 (16 * n)) (grant : grantPairs s n) :
    Exchanged s (runDecoded (exchangeCode n) s) n := by
  induction n generalizing s with
  | zero =>
    exact ⟨rfl, by simp [exchangeCode, runDecoded], by simp [exchangeCode, runDecoded],
      by simp [exchangeCode, runDecoded], remaining, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let next := runDecoded exchange s
    obtain ⟨leftLo, rightLo⟩ := grant 0 (by omega)
    obtain ⟨leftHi, rightHi⟩ := grant 1 (by omega)
    change WordAccess s.mem (s.readReg64 .x12 + 0#64) at leftLo
    change WordAccess s.mem (s.readReg64 .x13 + 0#64) at rightLo
    rw [BitVec.add_zero] at leftLo rightLo
    obtain ⟨memory, left, right, count, running, stack, pc, base, length, stride, shift, index, link⟩ :=
      exchange_effect s leftLo.read leftHi.read rightLo.read rightHi.read
        leftLo.write leftHi.write rightLo.write rightHi.write
    have nextGrant : grantPairs next n := by
      intro j within
      obtain ⟨a, b⟩ := grant (j + 2) (by omega)
      constructor
      · rw [memory, left, extend_addr]
        exact a.kept_exchange _ _
      · rw [memory, right, extend_addr]
        exact b.kept_exchange _ _
    have nextCount : next.readReg64 .x14 = BitVec.ofNat 64 (16 * n) :=
      count.trans ((congrArg (· - 16#64) remaining).trans (count_sub n))
    have tail := ih next (by omega) nextCount nextGrant
    rw [exchangeCode, Crypto.KzgCellIndices.ARM64.run_append]
    refine ⟨?_, ?_, ?_, ?_, tail.done, tail.running.trans running, tail.stack.trans stack,
      tail.base.trans base, tail.length.trans length, tail.stride.trans stride, tail.shift.trans shift,
      tail.index.trans index, tail.link.trans link⟩
    · rw [tail.memory, memory, left, right, exchangeMemory]
    · rw [tail.pc, pc, remaining]
      by_cases last : n = 0 <;> simp [count_last n fits, last]
    · rw [tail.left, left, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      exact congrArg (_ + ·) (BitVec.add_comm _ _)
    · rw [tail.right, right, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      exact congrArg (_ + ·) (BitVec.add_comm _ _)

end Crypto.KzgBitReversal.ARM64
