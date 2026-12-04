import Proofs.KzgFrFromBytes.RISCVCode
import Proofs.KzgFrFromBytes.Compare
import Proofs.ModularAdd.RISCVArithmetic
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.Kzg.FrFromBytes.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord sub_sltu)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)

def inputRegs (s : CPU) : Words := ⟨s.reg 12, s.reg 13, s.reg 14, s.reg 15⟩

def modulusWordsAt (s : CPU) : Words :=
  ⟨s.mem.read64 (s.reg 29), s.mem.read64 (s.reg 29 + 8#64),
   s.mem.read64 (s.reg 29 + 16#64), s.mem.read64 (s.reg 29 + 24#64)⟩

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

end Crypto.Kzg.FrFromBytes.RISCV64
