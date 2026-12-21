import Proofs.KzgRecoverCellsAndKzgProofs.Data
import Proofs.KzgComputeCellsAndKzgProofs.Storage

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs

open Crypto.Baseline (BorrowScope)
variable {l : Layout} {v : Input} {m n : Arm64.Memory}

def Published (l : Layout) (v : Input) (m : Arm64.Memory) :=
  reference v = (0,some (ExtendedCells.readCells l.output m,Fk20.readProofs l.out m))

theorem Published.transfer (h : Published l v m) (valid : l.Valid v)
    (cells : ∀ p, l.output.Contains p → n.cells p = m.cells p)
    (proofs : ∀ p, l.out.Contains p → n.cells p = m.cells p) : Published l v n := by
  have good : status v = 0 := (exits v).1.symm.trans (congrArg Prod.fst h)
  have ok := (exits v).2
  rw [if_pos good] at ok
  have result := Fk20.move_output (b := l.child v) valid.result cells
  have proof := ComputeCellsAndKzgProofs.move_proofs (valid.fk20 ok.1.space).1 proofs
  change ExtendedCells.readCells l.output n = ExtendedCells.readCells l.output m at result
  change Fk20.readProofs l.out n = Fk20.readProofs l.out m at proof
  unfold Published
  rw [result,proof]
  exact h

theorem short_iff (v : Input) :
    (reference v).1 = 1 ↔ v.capacity < BatchResult.required 0 := by
  rw [(exits v).1]
  unfold status
  split
  · simp_all only
  · rename_i h
    rw [iff_false_intro h]
    repeat' first | split | decide

#print axioms Published.transfer
#print axioms short_iff
end Crypto.Kzg.RecoverCellsAndKzgProofs
