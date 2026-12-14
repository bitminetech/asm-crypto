import Proofs.BlsFp12Frobenius.RISCVLinked
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.BlsFp6Mul.RISCV64 (view view_pc restore_replay)

theorem restore_multiply {scope : BorrowScope} {start initial small output : CPU} {events : List (List Access)}
    (run : BlsFp2MulStandard.RISCV64.Path start small events output) (anchor : start.pc = initial.pc)
    (actual : CPU) (seen : small = view scope actual) :
    ∃ out, BlsFp2MulStandard.RISCV64.Path initial actual events out ∧ output = view scope out ∧
      ∀ p, ¬ scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction run generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @segment current mid output first rest image span _ ih =>
    obtain ⟨next, replay, registers, front⟩ := restore_replay span actual seen
    obtain ⟨finish, remains, restored, back⟩ := ih next registers
    have code : image.addr start = image.addr initial := by
      cases image <;> simp only [BlsFp2MulStandard.RISCV64.Image.addr, anchor]
    rw [code] at replay
    exact ⟨finish, .segment image replay remains, restored,
      fun p away => (back p away).trans (front p away)⟩

end Crypto.BlsFp12Frobenius.RISCV64
