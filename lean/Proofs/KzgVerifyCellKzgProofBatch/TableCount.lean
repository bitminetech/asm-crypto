import Proofs.KzgVerifyCellKzgProofBatch.TableState

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Table
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word outside_store)
open EthLib.Cryptography.Kzg (KZGCommitment)
open VerifyBlobKzgProofBatch.StackSlots (same)

variable {l : Layout} {v : Input} {k : Stack} {m : Arm64.Memory} {p : Prefix}
  {i j col : Nat} {key : KZGCommitment}

open VerifyBlobKzgProofBatch.StackSlots (other)

theorem State.total (h : State l v k p m) (lt : p.size < v.commitments.size)
    (key : KZGCommitment) (x : Address) :
    ((update l v k p key m).write64 (k.body + 104#64) x).read64 (k.body + 112#64) =
      m.read64 (k.body + 112#64) := by
  have ptr := (h.room.location (show 0 < 2 by decide) (lt_of_le_of_lt p.sizes.1 lt)).2.2
  have dest := (h.room.location (show 1 < 2 by decide) lt).2.2
  rw [other _ _ _ _ _ (by decide +kernel),update,dest.unchanged _ _ _ (by decide)]
  simp only [retain,SearchSlots.step]
  split
  · rw [other _ _ _ _ _ (by decide +kernel),addPointer,ptr.unchanged _ _ _ (by decide),
      other _ _ _ _ _ (by decide +kernel)]
  · rw [other _ _ _ _ _ (by decide +kernel)]

#print axioms State.total
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
