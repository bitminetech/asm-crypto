import Proofs.KzgVerifyBlobKzgProofBatch.Result
import Proofs.KzgG1Lincomb.Request

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready Usable slot blobMsm blobData)
open Crypto.Kzg.G1Fft (HasPoint pointSlot)
open Crypto.Kzg.FrInverse (encodeValue decode_encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)

inductive Linear where
  | proofs | products | differences
  deriving DecidableEq

namespace Linear

def points (l : Linear) (n : Nat) :=
  532480 + (if l = Linear.differences then 416 else 144) * n

def weights (l : Linear) (n : Nat) :=
  532480 + (if l = Linear.products then 384 else 352) * n

def result : Linear → Nat
  | .proofs => 524352
  | .products => 524496
  | .differences => 524640

def request (l : Linear) (r : Region) (n : Nat) : G1Lincomb.Request where
  points := (slot r (l.points n) (144*n)).base
  scalars := (slot r (l.weights n) (32*n)).base
  count := (slot r (blobMsm n) 8).base
  work := (slot r (blobMsm n + 8) (37160 + 32*n)).base
  result := (slot r l.result 144).base
  n := n
  size := 37160 + 32*n

variable {r : Region} {capacity n : Nat} {m t : Arm64.Memory} {l : Linear}

theorem regions (l : Linear) (h : Ready r capacity n) :
    Usable r (l.points n) (144*n) ∧ Usable r (l.weights n) (32*n) ∧
    Usable r (blobMsm n) 8 ∧ Usable r (blobMsm n + 8) (37160 + 32*n) ∧
    Usable r l.result 144 := by
  have room := h.space
  cases l <;> simp only [result,points,weights,blobMsm,blobData] <;>
    refine ⟨h.usable _ _ ?_ ?_,h.usable _ _ ?_ ?_,h.usable _ _ ?_ ?_,h.usable _ _ ?_ ?_,
      h.usable _ _ ?_ ?_⟩ <;> simp <;> omega

theorem ready (l : Linear) (h : Ready r capacity n) :
    (l.request r n).Valid ∧ (l.request r n).Aligned := by
  have room := h.space
  have bound := h.valid
  unfold Region.Valid at bound
  obtain ⟨p,s,c,w,o⟩ := regions l h
  have limits : l.result + 144 ≤ l.points n ∧ l.result + 144 ≤ l.weights n ∧
      l.result + 144 ≤ blobMsm n ∧ l.points n + 144*n ≤ blobMsm n ∧
      l.weights n + 32*n ≤ blobMsm n ∧ 8 + (blobMsm n + 8) + (37160 + 32*n) ≤ r.bytes := by
    cases l <;> simp [points,weights,result,blobMsm,blobData] <;> omega
  obtain ⟨op,os,oc,pc,sc,room⟩ := limits
  refine ⟨⟨?_,?_,?_,p.valid,s.valid,c.valid,w.valid,o.valid,?_,?_⟩,
      p.aligned,s.aligned,c.aligned,w.aligned,o.aligned⟩
  · change 144*n < 2^64
    omega
  · change 8 ≤ 37160 + 32*n
    omega
  · change 37160 + 32*n < 2^64
    omega
  · exact fun a hit => h.separate (a := l.result) (al := 144) (b := blobMsm n+8)
      (bl := 37160 + 32*n) (by omega) room a ⟨hit.2,hit.1⟩
  · intro a shared writable
    rcases shared with hp | hs | hc <;> rcases writable with hw | ho
    · exact h.separate (a := l.points n) (al := 144*n) (by omega) room a ⟨hp,hw⟩
    · exact h.separate op (bl := 144*n) (by omega) a ⟨ho,hp⟩
    · exact h.separate (a := l.weights n) (al := 32*n) (by omega) room a ⟨hs,hw⟩
    · exact h.separate os (bl := 32*n) (by omega) a ⟨ho,hs⟩
    · exact h.separate (a := blobMsm n) (al := 8) (by omega) room a ⟨hc,hw⟩
    · exact h.separate oc (bl := 8) (by omega) a ⟨ho,hc⟩

theorem contained (l : Linear) (h : Ready r capacity n) (p : Address)
    (live : (l.request r n).live p) : r.Contains p := by
  obtain ⟨a,b,c,w,o⟩ := regions l h
  rcases live with (u|u|u)|(u|u)
  · exact a.inside p u
  · exact b.inside p u
  · exact c.inside p u
  · exact w.inside p u
  · exact o.inside p u

structure Stored (l : Linear) (r : Region) (n : Nat) (m : Arm64.Memory)
    (ps : Array Point) (xs : Array Fr) : Prop where
  count : m.read64 (l.request r n).count = BitVec.ofNat 64 n
  size : m.read64 (l.request r n).work = BitVec.ofNat 64 (37160 + 32*n)
  plen : ps.size = n
  xlen : xs.size = n
  point : ∀ i (hi : i < n), HasPoint m (pointSlot (l.request r n).data i) (ps[i]'(by omega))
  scalar : ∀ i (hi : i < n), Fft.cells (l.request r n).table m i = encodeValue (xs[i]'(by omega))

variable {ps : Array Point} {xs : Array Fr}

theorem Stored.inputs (h : Stored l r n m ps xs) : (l.request r n).Inputs m := by
  refine ⟨h.count,h.size,fun i hi => (h.point i hi).canonical,?_,?_⟩
  · intro i hi
    have p := h.point i hi
    rw [G1Fft.cells,p.value]
    exact p.curve
  · intro i hi
    rw [h.scalar i hi]
    exact encoded_canonical _

theorem Stored.arrays (h : Stored l r n m ps xs) :
    ((l.request r n).src m).toArray = ps ∧ ((l.request r n).xs m).toArray = xs := by
  constructor
  · apply Array.ext (by rw [Vector.size_toArray,h.plen]; rfl)
    intro i _ hi
    have lt := hi.trans_eq h.plen
    change ((l.request r n).src m)[i]'lt = _
    rw [G1Lincomb.Request.src,Vector.getElem_ofFn]
    exact (h.point i lt).value
  · apply Array.ext (by rw [Vector.size_toArray,h.xlen]; rfl)
    intro i _ hi
    have lt := hi.trans_eq h.xlen
    change ((l.request r n).xs m)[i]'lt = _
    rw [G1Lincomb.Request.xs,Fft.values,Vector.getElem_ofFn]
    simp only [h.scalar i lt,decode_encodeValue]

theorem Stored.result (h : Stored l r n m ps xs) {code : BitVec 64}
    (done : (l.request r n).Result m t code) :
    code = 0 ∧ HasPoint t (slot r l.result 144) (combine ps xs) := by
  have ok : code = 0 := done.2.2.1 (by
    change 8 + 32*n + 258*144 ≤ 37160 + 32*n
    omega)
  obtain ⟨v,eq,hp⟩ := done.2.1 ok
  rw [h.arrays.1,h.arrays.2, show (l.request r n).size = 37160 + 32*ps.size by rw [h.plen];rfl,
      combine_call (h.plen.trans h.xlen.symm)] at eq
  cases eq
  exact ⟨ok,hp⟩

#print axioms regions
#print axioms ready
#print axioms contained
#print axioms Stored.inputs
#print axioms Stored.arrays
#print axioms Stored.result

end Linear
end Crypto.Kzg.VerifyBlobKzgProofBatch
