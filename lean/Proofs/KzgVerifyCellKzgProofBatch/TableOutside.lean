import Proofs.KzgVerifyCellKzgProofBatch.TableState
import Proofs.KzgVerifyCellKzgProofBatch.RowPrefix

set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Table
open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsPairingCheck (outside_store)
open EthLib.Cryptography.Kzg (KZGCommitment bytesToKzgCommitment validateKzgG1Point)
open VerifyKzgProof (validation)
variable {l : Layout} {v : Input} {k : Stack} {p : Prefix} {key : KZGCommitment}

theorem Room.updateOutside (room : Room l v k) (m : Arm64.Memory)
    (lt : p.size < v.commitments.size) (key : KZGCommitment)
    (q : Address) (free : ¬k.full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (update l v k p key m).cells q = m.cells q := by
  obtain ⟨a,b,_⟩ := room.location (col := 1) (by decide) lt
  obtain ⟨c,d,_⟩ := room.location (col := 0) (by decide) (Nat.lt_of_le_of_lt p.sizes.1 lt)
  unfold update
  refine (outside_store _ _ a q (fun hit => away (b q hit))).trans ?_
  have keep := room.localWrite m 96#64 (BitVec.ofNat 64 (p.index key)) (by decide) q free
  simp only [retain,SearchSlots.step]
  split
  · refine (room.localWrite _ 88#64 _ (by decide) q free).trans ?_
    exact (outside_store _ _ c q (fun hit => away (d q hit))).trans keep
  · exact keep

private theorem accepted {b : EthLib.Cryptography.Kzg.Bytes48} {i : Nat}
    (ok : readCommitment (b,i) = .ok key) :
    b = key.bytes ∧ ∃ x, validateKzgG1Point key.bytes = .ok x := by
  rw [readCommitment,bytesToKzgCommitment,(validation _).1] at ok
  cases raw : validateKzgG1Point b with
  | error => rw [raw] at ok; contradiction
  | ok x =>
    rw [raw] at ok
    have eq : KZGCommitment.mk b = key := Except.ok.inj ok
    subst key
    exact ⟨rfl,x,raw⟩

theorem Prefix.Checked.lastKey (h : (p.push key).Checked v) (lt : p.size < v.commitments.size) :
    v.commitments[p.size] = key.bytes ∧ ∃ x, validateKzgG1Point key.bytes = .ok x := by
  have bound : p.rows.length < v.commitments.zipIdx.size := by simpa [Prefix.size] using lt
  have each := ReadRows.each h p.rows.length (by simp [Prefix.push]) bound
  simp only [Prefix.push,List.getElem_append_right (le_refl _),Nat.sub_self,List.getElem_cons_zero] at each
  rw [Array.getElem_zipIdx] at each
  exact accepted each

#print axioms Room.updateOutside
#print axioms Prefix.Checked.lastKey
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
