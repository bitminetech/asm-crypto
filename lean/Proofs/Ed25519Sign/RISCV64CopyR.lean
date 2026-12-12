import Proofs.Ed25519Sign.RISCV64Frame

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (CPU Access Instruction reg_put reg_advance reg_write memory_put memory_advance)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords)

private def copyWord (i : Nat) : List Op :=
  [scalar (.load .double 5 2 (BitVec.ofNat 64 (64 + 8 * i))) 2,
   scalar (.store .double 5 9 (BitVec.ofNat 64 (8 * i))) 4]

def copyR := copyWord 0 ++ copyWord 1 ++ copyWord 2 ++ copyWord 3 ++ [scalar (.addi 10 0 0#64) 2]

theorem copyR_decode : Segment.copySignature.code = copyR := by decide +kernel

set_option maxRecDepth 12000 in
theorem copiedR_effect (s : CPU) :
    let out := execute copyR s
    out.pc = s.pc + 26#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.reg 10#5 = 0#64 ∧ out.mem =
        (((s.mem.write64 (s.reg 9#5) (s.mem.read64 (s.reg 2#5 + 64#64))).write64
          (s.reg 9#5 + 8#64) ((s.mem.write64 (s.reg 9#5) (s.mem.read64 (s.reg 2#5 + 64#64))).read64 (s.reg 2#5 + 72#64))).write64
          (s.reg 9#5 + 16#64) ((execute (copyWord 0 ++ copyWord 1) s).mem.read64 (s.reg 2#5 + 80#64))).write64
          (s.reg 9#5 + 24#64) ((execute (copyWord 0 ++ copyWord 1 ++ copyWord 2) s).mem.read64 (s.reg 2#5 + 88#64)) := by
  simp (config := {decide := true}) [copyR, copyWord, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem copy_data (s : CPU) : dataEvents copyR s =
    [.read (s.reg 2#5 + 64#64) .double, .write (s.reg 9#5) .double,
     .read (s.reg 2#5 + 72#64) .double, .write (s.reg 9#5 + 8#64) .double,
     .read (s.reg 2#5 + 80#64) .double, .write (s.reg 9#5 + 16#64) .double,
     .read (s.reg 2#5 + 88#64) .double, .write (s.reg 9#5 + 24#64) .double] := by
  simp (config := {decide := true}) [copyR, copyWord, dataEvents, scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Instruction.step, Crypto.RISCV64.Op.accesses,
    reg_put, reg_advance, reg_write, memory_put, memory_advance]

private def copyWords : Nat → List Op
  | 0 => []
  | n + 1 => copyWords n ++ copyWord n

open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)

private theorem copyWord_effect (s : CPU) (i : Nat) :
    let out := execute (copyWord i) s
    out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.mem = s.mem.write64 (s.reg 9#5 + BitVec.ofNat 64 (8 * i))
        (s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i))) := by
  simp (config := {decide := true}) [copyWord, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]

def copiedWord (s : CPU) (i : Nat) : Crypto.RISCV64.Addr :=
  s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i))

private theorem copyWords_effect (s : CPU) (n : Nat) (count : n ≤ 4)
    (apart : ∀ (j : Nat), j < 32 →
      32 ≤ ((s.reg 2#5 + BitVec.ofNat 64 (64 + j)) - s.reg 9#5).toNat) :
    let out := execute (copyWords n) s
    out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.mem = writeWords s.mem (s.reg 9#5) (copiedWord s) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ i ih =>
    have seen := ih (by omega)
    simp only [copyWords, execute_append]
    let mid := execute (copyWords i) s
    have next := copyWord_effect mid i
    have word : mid.mem.read64 (mid.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i)) = copiedWord s i := by
      rw [show mid.reg 2#5 = s.reg 2#5 from seen.1, show mid.mem = _ from seen.2.2]
      apply read64_eq_of_cells
      intro b
      apply writeWords_outside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      have distance := apart (8 * i + b.val) (by have := b.isLt; omega)
      omega
    refine ⟨next.1.trans seen.1, next.2.1.trans seen.2.1, next.2.2.trans ?_⟩
    rw [word, show mid.reg 9#5 = s.reg 9#5 from seen.2.1, show mid.mem = _ from seen.2.2]
    rfl

theorem copyR_memory (s : CPU)
    (apart : ∀ (j : Nat), j < 32 →
      32 ≤ ((s.reg 2#5 + BitVec.ofNat 64 (64 + j)) - s.reg 9#5).toNat) :
    (execute copyR s).mem = writeWords s.mem (s.reg 9#5) (copiedWord s) 4 := by
  rw [show copyR = copyWords 4 ++ [scalar (.addi 10 0 0#64) 2] by decide +kernel, execute_append]
  rw [show ∀ t : CPU, (execute [scalar (.addi 10 0 0#64) 2] t).mem = t.mem from fun _ => rfl]
  exact (copyWords_effect s 4 (by decide) apart).2.2

#print axioms copiedR_effect
#print axioms copy_data

end Crypto.Ed25519.Sign.RISCV64
