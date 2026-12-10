import Proofs.BlsG1Mul.RISCVStandardAddView

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp6Mul.RISCV64 (view)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_child_transcript {base : BitVec 64} (entry actual : CPU)
    (c : Crypto.BlsG1Double.Standard.RISCV64.Invocation base)
    (sc : BorrowScope) (seen : c.cpu = view sc actual)
    (placement : c.cpu.pc = doubleBase entry.pc) :
    ∃ out events, Crypto.RISCV64.Linked.Replay (imagesAt entry) actual events out ∧
      Crypto.BlsG1Double.Standard.RISCV64.Transcript c (view sc out) events ∧
      Crypto.BlsG1Double.Standard.RISCV64.SerialResult c (view sc out) ∧
      (∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p) := by
  obtain ⟨small, events, path, transcript, result⟩ :=
    Crypto.BlsG1Double.Standard.RISCV64.serial c
  obtain ⟨out, restored, same, frame⟩ := restore_double_path path actual seen
  rw [same] at transcript result
  exact ⟨out, events, embed_double placement restored, transcript, result, frame⟩

theorem add_child_transcript {base : BitVec 64} (entry actual : CPU)
    (c : Crypto.BlsG1Add.Standard.RISCV64.Invocation base)
    (sc : BorrowScope) (seen : c.cpu = view sc actual)
    (placement : c.cpu.pc = addBase entry.pc) :
    ∃ out events, Crypto.RISCV64.Linked.Replay (imagesAt entry) actual events out ∧
      Crypto.BlsG1Add.Standard.RISCV64.Transcript c (view sc out) events ∧
      Crypto.BlsG1Add.Standard.RISCV64.SerialResult c (view sc out) ∧
      (∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p) := by
  obtain ⟨small, events, path, transcript, result⟩ :=
    Crypto.BlsG1Add.Standard.RISCV64.serial c
  obtain ⟨out, restored, same, frame⟩ := restore_add_path path actual seen
  rw [same] at transcript result
  exact ⟨out, events, embed_add placement restored, transcript, result, frame⟩

#print axioms double_child_transcript
#print axioms add_child_transcript
end Crypto.BlsG1Mul.Standard.RISCV64
