import Proofs.KzgFrInverse.RISCVTable
import Proofs.KzgFrInverse.RISCVLatch
import Proofs.X25519Invert.RISCV64Platform

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Kzg.FrPow (ExponentWords inverseWords)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op)

def readExponent (site : TestSite) : List Op :=
  tablePrefix ++ [shiftLimb, maskLimb, site.branch]

def runLatch (displacement : Addr) (s : CPU) :=
  (continueLoop displacement).step (decrement.step s)

def afterScan (s : CPU) : CPU :=
  run (readExponent .scan) (runLatch (-26#64) (run (readExponent .scan) s))

def ExponentLoaded (s : CPU) (e : ExponentWords := inverseWords) : Prop :=
  ∀ j : Fin 4, s.mem.read64 (s.reg 18#5 + BitVec.ofNat 64 (8 * j.val)) = e.word j.val

theorem run_append (left right : List Op) (s : CPU) :
    run (left ++ right) s = run right (run left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons i xs ih => exact ih (i.step s)

theorem run_keeps_register (instructions : List Op) (s : CPU) (r : Reg)
    (preserved : instructions.all (fun op => op.registerTarget != some r) = true) :
    (run instructions s).reg r = s.reg r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at preserved
    have untouched : op.registerTarget ≠ some r := by
      intro bad
      simp [bad] at preserved
    exact (ih (op.step s) preserved.2).trans (op.keeps_register s r untouched)

theorem read_exponent_effect {e : ExponentWords} (site : TestSite) (s : CPU) (i : Fin 256)
    (count : s.reg 19#5 = BitVec.ofNat 64 i.val) (loaded : ExponentLoaded s e) :
    let out := run (readExponent site) s
    out.pc = site.next (s.pc + 12#64) (e.value.testBit i.val) ∧
      out.reg 19#5 = s.reg 19#5 ∧ out.mem = s.mem := by
  obtain ⟨limb, counter, _, pc, memory⟩ := table_read s i count
  have index : i.val / 64 < 4 := by have := i.isLt; omega
  have literal : (run tablePrefix s).reg 5#5 = e.word (i.val / 64) :=
    limb.trans (loaded ⟨i.val / 64, index⟩)
  have tested := exponent_branch_at (e := e) site (run tablePrefix s) i (counter.trans count) literal
  unfold readExponent
  rw [run_append]
  exact ⟨tested.1.trans (congrArg (fun p => site.next p (e.value.testBit i.val)) pc),
    tested.2.1.trans counter, tested.2.2.trans memory⟩

theorem read_exponent_pointer (site : TestSite) (s : CPU) :
    (run (readExponent site) s).reg 18#5 = s.reg 18#5 := by
  apply run_keeps_register
  cases site <;> decide +kernel

theorem scan_latch_pointer (s : CPU) :
    (runLatch (-26#64) s).reg 18#5 = s.reg 18#5 := by
  exact run_keeps_register [decrement, continueLoop (-26#64)] s 18#5 (by decide +kernel)

theorem scan_effect (s : CPU) (count : s.reg 19#5 = 255#64) (loaded : ExponentLoaded s) :
    (afterScan s).pc = s.pc + 32#64 ∧ (afterScan s).reg 19#5 = 254#64 ∧
      (afterScan s).mem = s.mem := by
  let first := run (readExponent .scan) s
  let back := runLatch (-26#64) first
  have scanned := read_exponent_effect .scan s ⟨255, by decide⟩ count loaded
  have firstPC : first.pc = s.pc + 24#64 := by
    trans TestSite.scan.next (s.pc + 12#64) (inverseExponent.testBit 255)
    · exact scanned.1
    · rw [leading_scan_bit]
      simp only [TestSite.next, Bool.false_eq_true, if_false, BitVec.add_assoc]
      rfl
  have firstCount : first.reg 19#5 = 255#64 := scanned.2.1.trans count
  have returned := latch_effect first ⟨255, by decide⟩ (-26#64) firstCount
  have backPC : back.pc = s.pc := by
    change (runLatch (-26#64) first).pc = _
    have address : back.pc = (if 0 < (255 : Nat) then first.pc + (2#64 + (-26#64)) else first.pc + 6#64) := returned.1
    rw [address, if_pos (by decide : 0 < (255 : Nat)), firstPC, BitVec.add_assoc]
    simp
  have backCount : back.reg 19#5 = 254#64 := by
    have value := returned.2.1
    change back.reg 19#5 = _ at value
    rw [value, firstCount]
    rfl
  have backMem : back.mem = s.mem := returned.2.2.trans scanned.2.2
  have backExp : back.reg 18#5 = s.reg 18#5 :=
    (scan_latch_pointer first).trans (read_exponent_pointer .scan s)
  have table : ExponentLoaded back := fun j => by
    rw [backMem, backExp]
    exact loaded j
  have final := read_exponent_effect .scan back ⟨254, by decide⟩ backCount table
  refine ⟨?_, final.2.1.trans backCount, final.2.2.trans backMem⟩
  change (run (readExponent .scan) back).pc = _
  rw [final.1]
  change TestSite.scan.next (back.pc + 12#64) (inverseExponent.testBit 254) = _
  rw [second_scan_bit, backPC]
  simp only [TestSite.next, if_true, BitVec.add_assoc]
  rfl

end Crypto.Kzg.FrInverse.RISCV64
