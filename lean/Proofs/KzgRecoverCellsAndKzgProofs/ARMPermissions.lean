import Proofs.KzgRecoverCellsAndKzgProofs.Transfer
import Proofs.ARM64.ImportedZeroPad

set_option autoImplicit false
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsG1Neg (copiedMemory)

structure Mapped (m n : Memory) : Prop where
  read : ∀ p, m.canRead p 8 = true → n.canRead p 8 = true
  write : ∀ p, m.canWrite p 8 = true → n.canWrite p 8 = true

variable {m n : Memory}

theorem Mapped.word (h : Mapped m n) (p v : BitVec 64) : Mapped m (n.write64 p v) :=
  ⟨fun q a => canRead_write64 _ _ _ _ _ (h.read q a),
   fun q a => (canWrite_write64 _ _ _ _ _).trans (h.write q a)⟩

theorem Mapped.copy (h : Mapped m n) (p q : BitVec 64) (k : Nat) :
    Mapped m (copiedMemory k n p q) := by
  induction k generalizing n p q with
  | zero => exact h
  | succ k ih =>
    rw [copiedMemory]
    exact ih (h.word q (n.read64 p)) _ _

#print axioms Mapped.word
#print axioms Mapped.copy
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
