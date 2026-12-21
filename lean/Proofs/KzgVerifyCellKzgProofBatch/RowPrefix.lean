import Proofs.KzgVerifyCellKzgProofBatch.TablePoints

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch
open EthLib.Cryptography.Kzg (KzgError Bytes48 KZGCommitment KZGProof
  validateKzgG1Point bytesToKzgCommitment bytesToKzgProof)
open ComputeVerifyCellKzgProofBatchChallenge (array_success)
open BatchImages.CellParsing (complete)
open VerifyKzgProof (validation)

structure ReadRows {α β : Type} (f : α → Except KzgError β) (xs : Array α) (ys : List β) : Prop where
  size : ys.length ≤ xs.size
  each : ∀ (i : Nat) (hi : i < ys.length) (lt : i < xs.size), f xs[i] = .ok ys[i]

namespace ReadRows
variable {α β : Type} {f : α → Except KzgError β} {xs : Array α} {ys : List β} {y : β}

theorem empty (f : α → Except KzgError β) (xs : Array α) : ReadRows f xs [] :=
  ⟨Nat.zero_le _,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

theorem push (h : ReadRows f xs ys) (lt : ys.length < xs.size)
    (ok : f xs[ys.length] = .ok y) : ReadRows f xs (ys ++ [y]) := by
  constructor
  · simpa using lt
  intro i hi bound
  rw [List.getElem_append]
  split
  · exact h.each _ _ _
  · simp only [List.length_append,List.length_singleton] at hi
    have : i = ys.length := by omega
    subst i
    simpa using ok

theorem finished (h : ReadRows f xs ys) (done : ys.length = xs.size) :
    xs.mapM f = .ok ys.toArray := by
  have all : ∀ a ∈ xs, ∃ b, f a = .ok b := by
    intro a mem
    obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem mem
    exact ⟨_,h.each i (hi.trans_eq done.symm) hi⟩
  obtain ⟨out,res⟩ := complete all
  obtain ⟨size,each⟩ := array_success _ _ _ res
  rw [res]
  congr 1
  apply Array.ext
  · simp [size,done]
  intro i hi hj
  have lt := hi.trans_eq size
  exact Except.ok.inj ((each i lt hi).symm.trans (by simpa using h.each i (lt.trans_eq done.symm) lt))

theorem refused {i : Nat} {e : KzgError} (lt : i < xs.size) (err : f xs[i] = .error e) :
    ∃ bad, xs.mapM f = .error bad := by
  cases res : xs.mapM f with
  | error bad => exact ⟨_,rfl⟩
  | ok out =>
    obtain ⟨size,each⟩ := array_success _ _ _ res
    have eq := each i lt (lt.trans_eq size.symm)
    rw [err] at eq
    contradiction
end ReadRows

namespace Table.Prefix
variable {v : Input} {p : Prefix} {key : KZGCommitment} {e : KzgError} {x : VerifyBlobKzgProofBatch.Point}

def Checked (p : Prefix) (v : Input) := ReadRows readCommitment v.commitments.zipIdx p.rows

theorem Checked.push (h : p.Checked v) (lt : p.size < v.commitments.size)
    (bytes : v.commitments[p.size] = key.bytes)
    (ok : validateKzgG1Point key.bytes = .ok x) : (p.push key).Checked v := by
  apply ReadRows.push h (by simpa [size] using lt)
  change readCommitment (v.commitments.zipIdx[p.size]'_) = _
  rw [Array.getElem_zipIdx,bytes,readCommitment,bytesToKzgCommitment,(validation _).1,ok]
  cases key
  rfl

theorem Checked.complete (h : p.Checked v) (done : p.size = v.commitments.size) :
    v.commitments.zipIdx.mapM readCommitment = .ok p.rows.toArray :=
  ReadRows.finished h (by simpa [size] using done)

theorem rejected (ready : Ready v) (lt : p.size < v.commitments.size)
    (bad : validateKzgG1Point v.commitments[p.size] = .error e) : reference v = (13,none) := by
  have bound : p.size < v.commitments.zipIdx.size := by simpa using lt
  have eq : readCommitment v.commitments.zipIdx[p.size] = .error (.invalidCommitment (some p.size)) := by
    rw [Array.getElem_zipIdx,readCommitment,bytesToKzgCommitment,(validation _).1,bad,Nat.zero_add]
    rfl
  obtain ⟨_,err⟩ := ReadRows.refused bound eq
  exact ready.commitment_error err

#print axioms Checked.push
#print axioms Checked.complete
#print axioms rejected
end Table.Prefix
end Crypto.Kzg.VerifyCellKzgProofBatch
