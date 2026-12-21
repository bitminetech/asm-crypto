import Proofs.KzgVerifyCellKzgProofBatch.InterpolationReady
import Proofs.KzgVerifyCellKzgProofBatch.TotalOperands

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open EthLib.Cryptography.Kzg (CosetEvals)
open EthLib.Cryptography.Bls (Fr)
open BatchInverse (words residue slot scalar_same)
open FrInverse (encodeValue encoded_canonical)
open Table (Room)
open CellRow (make)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

variable {l : Layout} {v : Input} {y : Values} {es : Array CosetEvals} {i j : Nat}
  {k : Stack} {m n t : Arm64.Memory} {sum coeff : Array Fr}

def factor (l : Layout) (v : Input) (i j : Nat) := slot (make l v i).poly j

theorem factor_in (r : Room l v k) (lt : i < v.commitments.size) (hi : j < 64) :
    (factor l v i j).Valid ∧ Within (factor l v i j) (make l v i).poly := by
  have valid := (CellRow.make_valid r.space.valid r.ready lt).buffer.valid
  have fit : 32*j + 32 ≤ (make l v i).poly.bytes := by change _ ≤ 2048; omega
  exact ⟨regionSlice_valid _ _ _ valid fit,regionSlice_inside _ _ _ valid fit⟩

theorem slot_base (a : Region) (j : Nat) :
    a.base + (BitVec.ofNat 64 j <<< 5) = (slot a j).base := by
  simp only [slot,regionSlice,BitVec.ofNat_mul]
  bv_omega

private theorem at_word (a : Region) (m : Arm64.Memory) (d : Nat)
    (xs : List Fr) (eq : words a m d xs.length = xs.map encodeValue) (hi : j < xs.length) :
    residue m (slot a (d+j)).base = encodeValue xs[j] := by
  induction xs generalizing d j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.length_cons,words,List.map_cons,List.cons.injEq] at eq
    cases j with
    | zero => exact eq.1
    | succ j =>
      rw [List.getElem_cons_succ,show d + (j+1) = d+1+j by omega]
      exact ih (d+1) eq.2 (by simpa using hi)

attribute [local irreducible] words

structure Work (l : Layout) (v : Input) (y : Values) (es : Array CosetEvals)
    (i j : Nat) (sum coeff : Array Fr) (m : Arm64.Memory) : Prop where
  row : Row l v y es i sum coeff
  next : Source l v y es (i+1) m
  factors : ∀ a (hi : a < coeff.size), residue m (factor l v i a).base = encodeValue coeff[a]
  inner : Inner l v sum coeff row.power j m

theorem ReadyRow.start (h : ReadyRow l v y es i sum coeff m) : Work l v y es i 0 sum coeff m := by
  refine ⟨h.row,h.next,?_,h.inner⟩
  intro a ha
  have eq := at_word (make l v i).poly m 0 coeff.toList
    (by rw [Array.length_toList,h.row.len]; exact h.values) (j := a) (by simpa using ha)
  simpa only [Nat.zero_add,Array.getElem_toList] using eq

theorem Work.finish (h : Work l v y es i 64 sum coeff m) : Progress l v y es (i+1) m :=
  h.row.finish h.next h.inner

theorem Work.keep (h : Work l v y es i j sum coeff m) (r : Room l v k)
    (same : Unchanged m t (l.scratch v)) : Work l v y es i j sum coeff t := by
  have col (a : Nat) (ha : a < 11) : Unchanged m t (Columns.area l v a) :=
    fun q hit => same q ((Columns.usable r.space.valid r.ready a ha).inside q hit)
  have scalar (a : Nat) (hi : a < 64) : residue t (cell l v a).base = residue m (cell l v a).base :=
    scalar_same (location r hi).1 rfl (fun q hit => same q ((usable r).inside q ((location r hi).2 q hit)))
  refine ⟨h.row,h.next.move r (Nat.le_refl _) (col 5 (by decide)) (col 7 (by decide))
    (fun _ _ lt q hit => col 4 (by decide) q (row_inside r lt q hit)),?_,
    ⟨h.inner.width,h.inner.count,h.inner.bound,?_,?_⟩⟩
  · intro a ha
    have loc := factor_in r h.row.lt (ha.trans_eq h.row.len)
    exact (scalar_same loc.1 rfl (fun q hit => col 4 (by decide) q
      (row_inside r h.row.lt q (loc.2 q hit)))).trans (h.factors a ha)
  · exact fun a hi lt => (scalar a hi).trans (h.inner.written a hi lt)
  · exact fun a hi le => (scalar a hi).trans (h.inner.pending a hi le)

theorem Work.multiply (h : Work l v y es i j sum coeff m) (hi : j < 64)
    {out : Address} (z : Fft.LeafResult FrMul.referenceBytes m t
      (factor l v i j).base (Powers.cell l v i).base out) :
    residue t out = encodeValue ((coeff[j]'(hi.trans_eq h.row.len.symm)) * h.row.power) := by
  have encoded (a : Fr) : ofLE (toLE 32 (encodeValue a)) = encodeValue a := by
    rw [ofLE_toLE,Nat.mod_eq_of_lt ((encoded_canonical a).trans (by decide))]
  have eq := z.value
  rw [h.factors j (hi.trans_eq h.row.len.symm),h.next.power i (h.row.lt.trans_eq h.row.batch.powers.symm)] at eq
  have answer := congrArg ofLE (eq.trans (Fft.Field.answer .mul (encoded _) (encoded _)))
  have fits : residue t out < 256^32 := (Crypto.P256.ModAdd.ARM64.readLimbs t out).value_lt
  rw [ofLE_toLE,Nat.mod_eq_of_lt fits,encoded] at answer
  exact answer

theorem Work.add (h : Work l v y es i j sum coeff m) (hi : j < 64)
    {temp out : Address} (prod : residue m temp =
      encodeValue ((coeff[j]'(hi.trans_eq h.row.len.symm)) * h.row.power))
    (z : Fft.LeafResult FrAdd.referenceBytes m t (cell l v j).base temp out) :
    residue t out = encodeValue ((sum[j]'(hi.trans_eq h.row.width.symm)) +
      (coeff[j]'(hi.trans_eq h.row.len.symm)) * h.row.power) :=
  Totals.add_result z (h.inner.pending j hi (Nat.le_refl _)) prod

#print axioms factor_in
#print axioms slot_base
#print axioms ReadyRow.start
#print axioms Work.finish
#print axioms Work.keep
#print axioms Work.multiply
#print axioms Work.add
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
