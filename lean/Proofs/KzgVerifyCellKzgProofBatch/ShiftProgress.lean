import Proofs.KzgVerifyCellKzgProofBatch.ShiftLocations

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Stack)
open BatchInverse (residue scalar_same)
open Table (Room)
open Crypto.Reference.KzgCellIndices (indexValue)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
open FrInverse (encodeValue)

structure Progress (l : Layout) (v : Input) (a : Values) (i : Nat) (m : Arm64.Memory) : Prop where
  indices : BatchImages.IndexCheck.Stored l.indices (.cell v) m
  table : TableReady (l.work + 8) m
  size : a.shifts.size = v.commitments.size
  bound : i ≤ v.commitments.size
  values : ∀ j (lt : j < i), residue m (cell l v j).base =
    encodeValue (a.shifts[j]'(lt.trans_le (bound.trans_eq size.symm)))

variable {l : Layout} {v : Input} {k : Stack} {i : Nat} {m n : Arm64.Memory} {a : Values}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem start (ok : Values.Valid v cs es ps a) (idx : BatchImages.IndexCheck.Stored l.indices (.cell v) m)
    (table : TableReady (l.work + 8) m) : Progress l v a 0 m := by
  have size : a.shifts.size = v.commitments.size := by
    rw [BatchImages.ArrayLengths.parsed_size _ _ ok.shiftsOK,List.size_toArray,List.length_map,ok.indices]
  exact ⟨idx,table,size,Nat.zero_le _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Progress.step (h : Progress l v a i m) (r : Room l v k)
    (ok : Values.Valid v cs es ps a) (lt : i < v.commitments.size)
    (store : BatchInverse.Stored (cell l v i) m n
      (residue m (slot (l.work + 8) (indexValue (v.indices[i]'(lt.trans_eq ok.indices.symm)))).base)) :
    Progress l v a (i+1) n := by
  have narrow := (location r lt).2
  have outside := store.frame.widen narrow
  refine ⟨h.indices.keep (held r outside).1,?_,h.size,lt,?_⟩
  · intro j
    obtain ⟨valid,inside⟩ := source r j.isLt
    refine (scalar_same valid rfl ?_).trans (h.table j)
    exact fun q hit => outside q (fun bad => disjoint r q ⟨inside q hit,bad⟩)
  intro j hj
  by_cases current : j = i
  · subst j
    have input := lt.trans_eq ok.indices.symm
    exact store.result.trans (h.table.row ok input (lt.trans_eq h.size.symm)
      (indexBound ok.toReady input))
  have prior : j < i := by omega
  refine (scalar_same (location r (prior.trans lt)).1 rfl ?_).trans (h.values j prior)
  exact fun q hit => store.frame q (fun bad => separate r prior lt q ⟨hit,bad⟩)

theorem Progress.complete (h : Progress l v a v.commitments.size m)
    (i : Nat) (lt : i < a.shifts.size) :
    residue m (cell l v i).base = encodeValue a.shifts[i] :=
  h.values i (lt.trans_eq h.size)

#print axioms start
#print axioms Progress.step
#print axioms Progress.complete
end Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
