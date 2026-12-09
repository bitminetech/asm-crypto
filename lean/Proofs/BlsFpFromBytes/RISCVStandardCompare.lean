import Proofs.BlsFpFromBytes.RISCVStandardCode
import Proofs.ModularAdd.RISCVArithmetic
import Proofs.Poly1305.RISCV64Replay
import Proofs.BlsFpSub.WordBridge
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.BlsFpFromBytes.StandardRISCV64

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.BlsFpNeg (Words subLimbs)
open Crypto.Curve25519Sub (subWord)
open Crypto.P256.ModAdd.RISCV64 (flagWord sub_sltu)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def inputRegs (s : CPU) : Words := ⟨s.reg 12, s.reg 13, s.reg 14, s.reg 15, s.reg 16, s.reg 17⟩

def modulusWordsAt (s : CPU) : Words :=
  ⟨s.mem.read64 (s.reg 29), s.mem.read64 (s.reg 29 + 8#64), s.mem.read64 (s.reg 29 + 16#64),
   s.mem.read64 (s.reg 29 + 24#64), s.mem.read64 (s.reg 29 + 32#64), s.mem.read64 (s.reg 29 + 40#64)⟩

def compareOperands : List (Reg × Nat) := [(12,0), (13,8), (14,16), (15,24), (16,32), (17,40)]

def scratchReg (r : Reg) : Prop := r = 6 ∨ r = 7 ∨ r = 28 ∨ r = 5

private def borrowStep (s : CPU) (carry : Bool) (limb : Reg × Nat) : Bool :=
  (subWord (s.reg limb.1) (s.mem.read64 (s.reg 29 + BitVec.ofNat 64 limb.2)) carry).2

structure WordComparison (s out : CPU) (input : Reg) (off : Nat) (borrow : Bool) : Prop where
  borrowResult : out.reg 5 = flagWord (subWord (s.reg input) (s.mem.read64 (s.reg 29 + BitVec.ofNat 64 off)) borrow).2
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 20#64

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem word_compare (s : CPU) (input : Reg) (off : Nat) (borrow : Bool)
    (incoming : s.reg 5 = flagWord borrow)
    (distinct : input ≠ 0 ∧ input ≠ 6 ∧ input ≠ 7 ∧ input ≠ 28) :
    WordComparison s (execute (compareWord input off) s) input off borrow := by
  rcases distinct with ⟨n0,n6,n7,n28⟩
  change input ≠ 0#5 at n0
  change input ≠ 6#5 at n6
  change input ≠ 7#5 at n7
  change input ≠ 28#5 at n28
  constructor <;> simp (config := {decide := true}) [-BitVec.toNat_sub, compareWord, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, incoming, BitVec.add_assoc, n0, n6, n7, n28]
  have carryReg : s.regs[5] = flagWord borrow := by simpa [CPU.reg] using incoming
  rw [← Crypto.BlsFpSub.subWord_agrees]
  simpa [CPU.advance, CPU.reg, CPU.put, carryReg, n0, n6, n7, n28, incoming, -BitVec.toNat_sub] using
    (sub_sltu (s.reg input) (s.mem.read64 (s.reg 29 + BitVec.ofNat 64 off)) borrow).2

theorem compare_keeps (s : CPU) (input r : Reg) (off : Nat)
    (safe : (compareWord input off).all (fun op => !(op.target == some r)) = true) :
    (execute (compareWord input off) s).reg r = s.reg r := by
  generalize compareWord input off = ops at safe ⊢
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at safe
    exact (ih (op.step s) safe.2).trans (op.keeps_register s r safe.1)

private def compared (s : CPU) (limb : Reg × Nat) : CPU := execute (compareWord limb.1 limb.2) s


private theorem kept_reg (s : CPU) (limb : Reg × Nat) (r : Reg) (clean : ¬ scratchReg r) :
    (compared s limb).reg r = s.reg r := by
  apply compare_keeps
  change (!(some (6#5) == some r) && ((!(some (7#5) == some r)) &&
    ((!(some (28#5) == some r)) && ((!(some (28#5) == some r)) && ((!(some (5#5) == some r)) && true))))) = true
  simp only [scratchReg, not_or] at clean
  simp
  exact ⟨Ne.symm clean.1, Ne.symm clean.2.1, Ne.symm clean.2.2.1, Ne.symm clean.2.2.2⟩

private def SafeOperand (limb : Reg × Nat) : Prop := limb.1 ≠ 0 ∧ ¬ scratchReg limb.1

private theorem one_compare (s : CPU) (limb : Reg × Nat) (carry : Bool)
    (incoming : s.reg 5 = flagWord carry) (valid : SafeOperand limb) :
    let out := compared s limb
    out.reg 5 = flagWord (borrowStep s carry limb) ∧ out.mem = s.mem ∧ out.pc = s.pc + 20#64 := by
  have ⟨zero, clean⟩ := valid
  simp only [scratchReg, not_or] at clean
  have result := word_compare s limb.1 limb.2 carry incoming
    ⟨zero, clean.1, clean.2.1, clean.2.2.1⟩
  exact ⟨result.borrowResult, result.memory, result.pc⟩

private theorem carry_inputs {s t : CPU} (limbs : List (Reg × Nat)) (carry : Bool)
    (memory : t.mem = s.mem) (reg : ∀ r, ¬ scratchReg r → t.reg r = s.reg r)
    (valid : ∀ limb ∈ limbs, SafeOperand limb) :
    limbs.foldl (borrowStep t) carry = limbs.foldl (borrowStep s) carry := by
  induction limbs generalizing carry with
  | nil => rfl
  | cons limb rest ih =>
    have same : borrowStep t carry limb = borrowStep s carry limb := by
      unfold borrowStep
      rw [memory, reg limb.1 (valid _ List.mem_cons_self).2, reg 29 (by unfold scratchReg; decide)]
    simp only [List.foldl_cons, same]
    exact ih _ (fun item member => valid item (List.mem_cons_of_mem _ member))

private def compareSequence (limbs : List (Reg × Nat)) : List Op :=
  limbs.flatMap fun limb => compareWord limb.1 limb.2

private structure SequenceResult (s out : CPU) (limbs : List (Reg × Nat)) (carry : Bool) : Prop where
  borrow : out.reg 5 = flagWord (limbs.foldl (borrowStep s) carry)
  memory : out.mem = s.mem
  pc : out.pc = s.pc + BitVec.ofNat 64 (20 * limbs.length)
  stable : ∀ r, ¬ scratchReg r → out.reg r = s.reg r

private theorem compare_sequence (limbs : List (Reg × Nat)) (s : CPU) (carry : Bool)
    (incoming : s.reg 5 = flagWord carry) (valid : ∀ limb ∈ limbs, SafeOperand limb) :
    SequenceResult s (execute (compareSequence limbs) s) limbs carry := by
  induction limbs generalizing s carry with
  | nil => exact ⟨incoming, rfl, by simp [compareSequence, execute], fun _ _ => rfl⟩
  | cons limb rest ih =>
    have ⟨flag, memory, pc⟩ := one_compare s limb carry incoming (valid _ List.mem_cons_self)
    have subset item (member : item ∈ rest) := valid item (List.mem_cons_of_mem _ member)
    have tail := ih (compared s limb) (borrowStep s carry limb) flag subset
    have kept := kept_reg s limb
    simp only [compareSequence, List.flatMap_cons]
    rw [execute_append]
    change SequenceResult s (execute (compareSequence rest) (compared s limb)) (limb :: rest) carry
    refine ⟨tail.borrow.trans (congrArg flagWord (carry_inputs rest _ memory kept subset)),
      tail.memory.trans memory, ?_, fun r clean => (tail.stable r clean).trans (kept r clean)⟩
    rw [tail.pc, pc, BitVec.add_assoc, List.length_cons, Nat.mul_succ, BitVec.ofNat_add]
    rw [BitVec.add_comm (BitVec.ofNat 64 (20 * rest.length))]

structure Comparison (s out : CPU) : Prop where
  borrow : out.reg 5 = flagWord (subLimbs (inputRegs s) (modulusWordsAt s)).2
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 120#64
  stable : ∀ r, ¬ scratchReg r → out.reg r = s.reg r

private theorem compare_limbs_code : compareSequence compareOperands = compareLimbs := by decide +kernel

theorem compare_effect (s : CPU) (incoming : s.reg 5 = 0#64) : Comparison s (execute compareLimbs s) := by
  have safe : ∀ limb ∈ compareOperands, SafeOperand limb := by
    intro limb member
    simp only [compareOperands, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold SafeOperand scratchReg <;> decide
  rw [← compare_limbs_code]
  have h := compare_sequence compareOperands s false incoming safe
  refine ⟨?_, h.memory, h.pc, h.stable⟩
  rw [h.borrow]
  simp only [compareOperands, borrowStep, List.foldl_cons, List.foldl_nil, inputRegs, modulusWordsAt,
    subLimbs, BitVec.ofNat_eq_ofNat, BitVec.add_zero]

theorem test_effect (s : CPU) :
    test.step s = {s with pc := s.pc + (if s.reg 5 = 0#64 then 60#64 else 4#64)} := by
  simp [test, testOffset, rejectOffset, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, CPU.advance]
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp only [zero, beq_iff_eq]
  split <;> simp_all

end Crypto.BlsFpFromBytes.StandardRISCV64
