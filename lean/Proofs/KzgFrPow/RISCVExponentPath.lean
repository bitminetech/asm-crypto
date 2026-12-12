import Proofs.KzgFrInverse.RISCVTable
import Proofs.KzgFrPow.RISCVBitPath
import Proofs.KzgFrPow.RISCVProduct
import Proofs.KzgFrInverse.RISCVLatch
import Proofs.X25519Invert.RISCV64Platform

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Kzg.FrInverse.RISCV64 (tablePrefix tableAddress table_read continueLoop decrement)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op)

def readExponent (site : TestSite) : List Op :=
  tablePrefix ++ [shiftLimb, maskLimb, site.branch]

def runLatch (displacement : Addr) (s : CPU) :=
  (continueLoop displacement).step (decrement.step s)

def ExponentLoaded (s : CPU) (e : ExponentWords) : Prop :=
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

end Crypto.Kzg.FrPow.RISCV64
