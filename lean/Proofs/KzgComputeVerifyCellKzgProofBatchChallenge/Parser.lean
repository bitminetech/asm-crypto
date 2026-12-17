import Reference.KzgComputeVerifyCellKzgProofBatchChallenge
import Proofs.KzgCellChallenge.EthLib
import Proofs.KzgBlobToPoly.ReferencePrefix
import EthLib.Cryptography.Proofs.Montgomery

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (Cell KzgError fieldElementBytes cellToCosetEvals
  bytesToBlsField bytesToBlsFields blsFieldToBytes)
open EthLib.Cryptography.Kzg.Constants (FIELD_ELEMENTS_PER_CELL BYTES_PER_FIELD_ELEMENT)
open Crypto.Kzg.CellChallenge (Evaluations encodeCell)
open Crypto.Kzg.BlobToPoly (prefixOutcome writtenPrefix)

def fields (cell : Cell) :=
  List.ofFn (n := 64) fun i => fieldElementBytes (k := 64) cell i

theorem parser (cell : Cell) :
    (cellToCosetEvals cell).map (·.map FrInverse.encode) =
      (prefixOutcome 0 (fields cell)).map List.toArray :=
  BlobToPoly.reference_outcome (count := 64) cell

theorem parse_status (cell : Cell) :
    BlobToPoly.status (fields cell) = 0 ↔ ∃ values, cellToCosetEvals cell = .ok values := by
  have h := parser cell
  unfold prefixOutcome at h
  unfold BlobToPoly.status
  by_cases fit : (writtenPrefix (fields cell)).length = (fields cell).length
  · rw [if_pos fit] at h ⊢
    cases e : cellToCosetEvals cell <;> rw [e] at h
    · cases h
    exact iff_of_true rfl ⟨_,rfl⟩
  rw [if_neg fit] at h ⊢
  refine iff_of_false (by decide) ?_
  rintro ⟨vs,e⟩
  rw [e] at h
  cases h

private theorem list_success {α β ε : Type} (f : α → Except ε β) (xs : List α) (ys : List β)
    (ok : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
      f xs[i] = .ok ys[i] := by
  induction xs generalizing ys with
  | nil =>
    change Except.ok [] = Except.ok ys at ok
    cases ok
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases ex : f x <;> rw [ex] at ok
    · cases ok
    cases et : xs.mapM f <;> rw [et] at ok
    · cases ok
    cases ok
    obtain ⟨len,atIndex⟩ := ih _ et
    refine ⟨congrArg Nat.succ len, ?_⟩
    intro i hx hy
    cases i with
    | zero => exact ex
    | succ i => exact atIndex i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

theorem array_success {α β ε : Type} (f : α → Except ε β) (xs : Array α) (ys : Array β)
    (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ (i : Nat) (hx : i < xs.size) (hy : i < ys.size),
      f xs[i] = .ok ys[i] := by
  rw [Array.mapM_eq_mapM_toList] at ok
  cases e : xs.toList.mapM f <;> rw [e] at ok
  · cases ok
  cases ok
  simpa using list_success f xs.toList _ e

private theorem roundTrip (b : Vector UInt8 32) (v : Fr) (h : bytesToBlsField b = .ok v) :
    blsFieldToBytes v = b := by
  unfold bytesToBlsField at h
  cases e : Fr.fromBytesBE b <;> rw [e] at h
  · cases h
  rename_i a
  have av : a = v := Except.ok.inj h
  subst a
  apply Vector.toList_inj.mp
  have value := (Fr.fromBytesBE_ok e).1
  have enc : EthLib.Base.ByteOrder.toBE 32 v.val = b :=
    (congrArg (EthLib.Base.ByteOrder.toBE 32) value).trans (EthLib.Base.ByteOrder.toBE_ofBE b)
  have ve := congrArg (fun w : Vector UInt8 32 => w.toList) enc
  change (Montgomery.toBytesBE v).data.toList = _
  rw [Montgomery.toBytesBE_eq]
  unfold Fr.val at ve
  exact ve

private theorem mapError_ok {α ε : Type} {v : α} {r : Except ε α} {f : ε → ε}
    (h : r.mapError f = .ok v) : r = .ok v := by
  cases r with
  | ok => exact h
  | error => cases h

private theorem repack {k : Nat} (v : Vector (Vector UInt8 32) k) (cell : Vector UInt8 (k*32))
    (step : ∀ j : Fin k, v[j.val] = fieldElementBytes (k := k) cell j) :
    v.flatten = cell := by
  apply Vector.ext
  intro i hi
  have d : i / 32 < k := by omega
  rw [Vector.getElem_flatten,step ⟨i / 32,d⟩]
  simp only [fieldElementBytes,Vector.getElem_ofFn,BYTES_PER_FIELD_ELEMENT]
  congr 1
  omega

theorem canonical_cell (cell : Cell) (vs : Array Fr) (ok : cellToCosetEvals cell = .ok vs) :
    ∃ values : Evaluations, values.toArray = vs ∧ encodeCell values = cell := by
  unfold cellToCosetEvals bytesToBlsFields at ok
  obtain ⟨size,each⟩ := array_success _ _ _ ok
  rw [Array.size_finRange] at size
  refine ⟨⟨vs,size⟩,rfl,?_⟩
  apply repack (k := 64)
  intro i
  have step := each i.val (by rw [Array.size_finRange]; exact i.isLt) (by rw [size]; exact i.isLt)
  rw [Array.getElem_finRange] at step
  have parsed : bytesToBlsField (fieldElementBytes (k := 64) cell i) =
      .ok (vs[i.val]'(by rw [size]; exact i.isLt)) := mapError_ok step
  exact (Vector.getElem_map (xs := (⟨vs,size⟩ : Evaluations)) (f := blsFieldToBytes)
    (i := i.val) i.isLt).trans (roundTrip _ _ parsed)

#print axioms canonical_cell
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
