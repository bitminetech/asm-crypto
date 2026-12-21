import Models.KzgVerifyCellKzgProofBatchImage
import Models.KzgRecoverCellsAndKzgProofsImage

set_option autoImplicit false
namespace Crypto.Kzg.BatchImages

inductive CellRoutine where
  | verify
  | recover

namespace CellRoutine
abbrev Call := Nat × String × Int

def target (c : Call) (base : BitVec 64) := base + BitVec.ofInt 64 c.2.2
def link (width : Nat) (c : Call) (base : BitVec 64) := base + BitVec.ofNat 64 (c.1 + width)

def checked (calls : List Call) (test : Call → Bool) : Bool :=
  calls.all fun c => decide (c.1 < 2^64) && test c

theorem extract {calls : List Call} {test : Call → Bool} {c : Call}
    (all : checked calls test = true) (member : c ∈ calls) :
    c.1 < 2^64 ∧ test c = true := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp all c member

theorem destination (c : Call) (base : BitVec 64) :
    base + BitVec.ofNat 64 c.1 + BitVec.ofInt 64 (c.2.2 - c.1) = target c base := by
  unfold target
  rw [BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add]
  congr 2
  omega

#print axioms extract
#print axioms destination
end CellRoutine
end Crypto.Kzg.BatchImages
