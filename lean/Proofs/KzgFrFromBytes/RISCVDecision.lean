import Proofs.KzgFrFromBytes.RISCVCompare
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.Kzg.FrFromBytes.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

private def borrowAfter (s : CPU) (off : Nat) (input : Reg) (carry : Bool) : Bool :=
  (subWord (s.reg input) (s.mem.read64 (s.reg 29 + BitVec.ofNat 64 off)) carry).2

private def compared (s : CPU) (off : Nat) (input : Reg) : CPU :=
  execute (compareWord input off) s

private theorem retained (s : CPU) (off : Nat) (input r : Reg)
    (h0 : r ≠ 6) (h1 : r ≠ 7) (h2 : r ≠ 28) (h3 : r ≠ 5) :
    (compared s off input).reg r = s.reg r := by
  apply compare_keeps
  change (!(some (6#5) == some r) && ((!(some (7#5) == some r)) &&
    ((!(some (28#5) == some r)) && ((!(some (28#5) == some r)) && ((!(some (5#5) == some r)) && true))))) = true
  simp
  exact ⟨Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3⟩

private theorem borrow_stable (s : CPU) (off : Nat) (input r : Reg) (next : Nat) (carry : Bool)
    (h0 : r ≠ 6) (h1 : r ≠ 7) (h2 : r ≠ 28) (h3 : r ≠ 5)
    (memory : (compared s off input).mem = s.mem) :
    borrowAfter (compared s off input) next r carry = borrowAfter s next r carry := by
  rw [borrowAfter, borrowAfter, retained _ _ _ _ h0 h1 h2 h3,
    retained s off input 29 (by decide) (by decide) (by decide) (by decide), memory]

structure Comparison (s out : CPU) : Prop where
  borrowResult : out.reg 5 = flagWord (subLimbs (inputRegs s) (modulusWordsAt s)).2
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 80#64
  registers : ∀ r : Reg, r ≠ 6 → r ≠ 7 → r ≠ 28 → r ≠ 5 → out.reg r = s.reg r

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem compare_effect (s : CPU) (start : s.reg 5 = 0#64) : Comparison s (execute compareLimbs s) := by
  rw [compareLimbs, execute_append, execute_append, execute_append]
  let a := compared s 0 12
  let b := compared a 8 13
  let c := compared b 16 14
  let d := compared c 24 15
  change Comparison s d
  have h0 := word_compare s 12 0 false start (by decide)
  have i0 : a.reg 5 = flagWord (borrowAfter s 0 12 false) := h0.borrowResult
  have h1 := word_compare a 13 8 _ i0 (by decide)
  have i1 : b.reg 5 = flagWord (borrowAfter s 8 13 (borrowAfter s 0 12 false)) :=
    h1.borrowResult.trans (congrArg flagWord (borrow_stable s 0 12 13 8 _ (by decide) (by decide)
      (by decide) (by decide) h0.memory))
  have h2 := word_compare b 14 16 _ i1 (by decide)
  have i2 : c.reg 5 = flagWord (borrowAfter s 16 14 (borrowAfter s 8 13 (borrowAfter s 0 12 false))) := by
    have eq : c.reg 5 = flagWord (borrowAfter b 16 14 _) := h2.borrowResult
    rw [eq, borrow_stable a 8 13 14 16 _ (by decide) (by decide) (by decide) (by decide) h1.memory,
      borrow_stable s 0 12 14 16 _ (by decide) (by decide) (by decide) (by decide) h0.memory]
  have h3 := word_compare c 15 24 _ i2 (by decide)
  constructor
  · have eq : d.reg 5 = flagWord (borrowAfter c 24 15 _) := h3.borrowResult
    rw [eq, borrow_stable b 16 14 15 24 _ (by decide) (by decide) (by decide) (by decide) h2.memory,
      borrow_stable a 8 13 15 24 _ (by decide) (by decide) (by decide) (by decide) h1.memory,
      borrow_stable s 0 12 15 24 _ (by decide) (by decide) (by decide) (by decide) h0.memory]
    simp only [borrowAfter, inputRegs, modulusWordsAt, subLimbs, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  · exact h3.memory.trans (h2.memory.trans (h1.memory.trans h0.memory))
  · have p0 : a.pc = s.pc + 20#64 := h0.pc
    have p1 : b.pc = a.pc + 20#64 := h1.pc
    have p2 : c.pc = b.pc + 20#64 := h2.pc
    have p3 : d.pc = c.pc + 20#64 := h3.pc
    rw [p3, p2, p1, p0]
    simp only [BitVec.add_assoc]
    rfl
  · intro r n0 n1 n2 n3
    exact (retained c 24 15 r n0 n1 n2 n3).trans ((retained b 16 14 r n0 n1 n2 n3).trans
      ((retained a 8 13 r n0 n1 n2 n3).trans (retained s 0 12 r n0 n1 n2 n3)))

theorem test_effect (s : CPU) :
    test.step s = {s with pc := s.pc +
      (if s.reg 5 = 0#64 then BitVec.ofNat 64 (riscvRejectOffset - riscvCompareOffset) else 4#64)} := by
  simp [test, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, CPU.advance]
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp only [zero, beq_iff_eq]
  split <;> simp_all

end Crypto.Kzg.FrFromBytes.RISCV64
