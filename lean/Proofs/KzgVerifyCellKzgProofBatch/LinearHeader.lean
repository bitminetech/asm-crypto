import Proofs.KzgVerifyCellKzgProofBatch.LinearProofs

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Linear
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open G1Fft (HasPoint same_point)
open FrInverse (decode_encodeValue encoded_canonical)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
open BatchImages.Workspace (slot cellMsm)

/-- RISC-V passes a separate count and reuses a single capacity across the four calls. -/
structure Header where
  count : Address
  work : Address
  size : Nat

def Header.request (z : Header) (k : Linear) (l : Layout) (v : Input) (kept : Nat) :=
  { k.request l v kept with count := z.count, work := z.work, size := z.size }

def native (k : Linear) (l : Layout) (v : Input) (kept : Nat) : Header :=
  let q := k.request l v kept
  ⟨q.count,q.work,q.size⟩

def separate (l : Layout) (v : Input) (ptr : Address) : Header :=
  ⟨ptr,(Columns.area l v 10).base,39208 + 32*v.commitments.size⟩

structure Filled (k : Linear) (l : Layout) (v : Input) (a : Values) (z : Header) (m : Arm64.Memory) : Prop where
  count : m.read64 z.count = BitVec.ofNat 64 (Linear.count v.commitments.size a.points.size k)
  size : m.read64 z.work = BitVec.ofNat 64 z.size
  data : Data k l v a m

variable {a : Values} {l : Layout} {v : Input} {k : Linear} {z : Header} {m t : Arm64.Memory}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem Data.keep (h : Data k l v a m) (ok : Values.Valid v cs es ps a)
    (valid : l.Valid v)
    (pts : Unchanged m t (k.request l v a.points.size).data)
    (scalars : Unchanged m t (k.request l v a.points.size).table) : Data k l v a t := by
  obtain ⟨short,len,w⟩ := lengths ok k
  have r := (ready k valid ok.space short).1
  constructor
  · intro i hi
    have fit : 144 * i + 144 ≤ (k.request l v a.points.size).data.bytes := by
      change _ ≤ 144 * Linear.count v.commitments.size a.points.size k
      omega
    exact (h.point i hi).move (same_point (regionSlice_valid _ _ _ r.data fit) rfl
      (fun q hit => pts q (regionSlice_inside _ _ _ r.data fit q hit)))
  · intro i hi
    have fit : 32 * i + 32 ≤ (k.request l v a.points.size).table.bytes := by
      change _ ≤ 32 * Linear.count v.commitments.size a.points.size k
      omega
    exact (BatchInverse.scalar_same (regionSlice_valid _ _ _ r.table fit) rfl
      (fun q hit => scalars q (regionSlice_inside _ _ _ r.table fit q hit))).trans (h.scalar i hi)

theorem Filled.inputs (h : Filled k l v a z m) (ok : Values.Valid v cs es ps a) :
    (z.request k l v a.points.size).Inputs m := by
  obtain ⟨_,len,w⟩ := lengths ok k
  refine ⟨h.count,h.size,?_,?_,?_⟩
  · intro i hi
    exact (h.data.point i (hi.trans_eq len.symm)).canonical
  · intro i hi
    have p := h.data.point i (hi.trans_eq len.symm)
    simp only [Header.request,G1Lincomb.Request.data,G1Fft.cells] at *
    rw [p.value]
    exact p.curve
  · intro i hi
    change Fft.cells (k.request l v a.points.size).table m i < Crypto.Kzg.FrSub.modulus
    rw [h.data.scalar i (hi.trans_eq w.symm)]
    exact encoded_canonical _

theorem Filled.arrays (h : Filled k l v a z m) (ok : Values.Valid v cs es ps a) :
    let q := z.request k l v a.points.size
    (q.src m).toArray = (a.terms v k).1 ∧ (q.xs m).toArray = (a.terms v k).2 := by
  obtain ⟨_,len,w⟩ := lengths ok k
  constructor
  · apply Array.ext (by rw [Vector.size_toArray,len]; rfl)
    intro i _ hi
    change ((z.request k l v a.points.size).src m)[i]'(hi.trans_eq len) = _
    rw [G1Lincomb.Request.src,Vector.getElem_ofFn]
    exact (h.data.point i hi).value
  · apply Array.ext (by rw [Vector.size_toArray,w]; rfl)
    intro i _ hi
    change ((z.request k l v a.points.size).xs m)[i]'(hi.trans_eq w) = _
    rw [G1Lincomb.Request.xs,Fft.values,Vector.getElem_ofFn]
    change FrInverse.decodeValue (Fft.cells (k.request l v a.points.size).table m i) = _
    rw [h.data.scalar i hi,decode_encodeValue]

theorem Filled.result (h : Filled k l v a z m) (ok : Values.Valid v cs es ps a)
    (room : 37160 + 32*Linear.count v.commitments.size a.points.size k ≤ z.size)
    {code : Address} (done : (z.request k l v a.points.size).Result m t code) :
    code = 0 ∧ HasPoint t (slot (l.scratch v) k.result 144) (a.term v k) := by
  have zero : code = 0 := done.2.2.1 (by
    change 8 + 32*Linear.count v.commitments.size a.points.size k + 258*144 ≤ z.size
    omega)
  obtain ⟨p,eq,hp⟩ := done.2.1 zero
  rw [(h.arrays ok).1,(h.arrays ok).2] at eq
  have fit : ¬ (z.request k l v a.points.size).size < G1Lincomb.required (a.terms v k).1.size := by
    rw [(lengths ok k).2.1]
    change ¬ z.size < 8 + 32*Linear.count v.commitments.size a.points.size k + 258*144
    omega
  rw [G1Lincomb.reference,if_neg fit,VerifyBlobKzgProofBatch.combine_ok (ok.lengths k)] at eq
  cases eq
  exact ⟨zero,hp⟩

#print axioms Data.keep
#print axioms Filled.inputs
#print axioms Filled.arrays
#print axioms Filled.result
end Crypto.Kzg.VerifyCellKzgProofBatch.Linear
