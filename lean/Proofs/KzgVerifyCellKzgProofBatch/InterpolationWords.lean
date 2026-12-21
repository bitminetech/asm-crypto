import Proofs.KzgVerifyCellKzgProofBatch.InterpolationCopy

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.BlsPairingCheck (outside_store keep_word)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
variable {l : Layout} {v : Input} {k : Stack} {m n : Arm64.Memory} {a b : Nat}

theorem write_frame (r : Table.Room l v k) (m : Arm64.Memory) (x : Address)
    (fits : a + 8 ≤ k.localFrame.bytes) :
    Layout.StackOnly k m (m.write64 (k.body + BitVec.ofNat 64 a) x) := by
  have valid := Stack.local_valid r.space.room
  intro q free
  exact outside_store _ _ (regionSlice_valid _ _ _ valid fits) q
    (fun bad => free (Stack.local_in r.space.room q (regionSlice_inside _ _ _ valid fits q bad)))

theorem write_keeps (r : Table.Room l v k) (m : Arm64.Memory) (x : Address)
    (fit : a + 8 ≤ k.localFrame.bytes) (fits : b + 8 ≤ k.localFrame.bytes)
    (away : a + 8 ≤ b ∨ b + 8 ≤ a) :
    (m.write64 (k.body + BitVec.ofNat 64 a) x).read64 (k.body + BitVec.ofNat 64 b) =
      m.read64 (k.body + BitVec.ofNat 64 b) := by
  have valid := Stack.local_valid r.space.room
  have same : Unchanged m (m.write64 (k.body + BitVec.ofNat 64 a) x) (regionSlice k.localFrame b 8) := by
    intro q hit
    apply outside_store _ _ (regionSlice_valid _ _ _ valid fit)
    intro bad
    rcases away with lt|gt
    · exact regionSlices_disjoint _ _ _ _ _ valid lt fits q ⟨bad,hit⟩
    · exact regionSlices_disjoint _ _ _ _ _ valid gt fit q ⟨hit,bad⟩
  exact keep_word same (regionSlice_valid _ _ _ valid fits)

#print axioms write_frame
#print axioms write_keeps
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
