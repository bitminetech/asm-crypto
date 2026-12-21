import Proofs.KzgVerifyCellKzgProofBatch.Layout
import Proofs.KzgVerifyCellKzgProofBatch.Outcome
import Proofs.KzgG1Lincomb.Request

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Linear

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open BatchImages.Workspace (slot cellMsm cellData)
open BatchImages.ArrayLengths (parsed_size)
open Crypto.Kzg.G1Fft (HasPoint pointSlot)
open Crypto.Kzg.FrInverse (encodeValue decode_encodeValue encoded_canonical)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)

/-- Both proof combinations use the original n points. Only the commitment
combination uses the retained count. -/
def count (n kept : Nat) : Linear → Nat
  | .proofs | .scaled => n
  | .commitments => kept
  | .interpolant => 64

def result : Linear → Nat
  | .proofs => 268416
  | .commitments => 268560
  | .interpolant => 268704
  | .scaled => 268848

def weights (n : Nat) : Linear → Nat
  | .proofs => 278528 + 2352*n
  | .commitments => 278528 + 2384*n
  | .interpolant => 262240
  | .scaled => 278528 + 2448*n

def points (l : Layout) (v : Input) (kept : Nat) : Linear → Region
  | .proofs | .scaled => slot (l.scratch v) (278528 + 160*v.commitments.size) (144*v.commitments.size)
  | .commitments => slot (l.scratch v) (278528 + 16*v.commitments.size) (144*kept)
  | .interpolant => regionSlice l.setup 589824 (144*64)

def request (k : Linear) (l : Layout) (v : Input) (kept : Nat) : G1Lincomb.Request :=
  let n := v.commitments.size
  let len := count n kept k
  let r := l.scratch v
  ⟨(points l v kept k).base,(slot r (weights n k) (32*len)).base,
    (slot r (cellMsm n) 8).base,(slot r (cellMsm n + 8) (37160 + 32*len)).base,
    (slot r k.result 144).base,len,37160 + 32*len⟩

variable {l : Layout} {v : Input} {a : Values} {kept : Nat} {k : Linear} {m t : Arm64.Memory}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem lengths (h : Values.Valid v cs es ps a) (k : Linear) :
    a.points.size ≤ v.commitments.size ∧
    (a.terms v k).1.size = count v.commitments.size a.points.size k ∧
    (a.terms v k).2.size = count v.commitments.size a.points.size k := by
  have n : cs.size = v.commitments.size := by simpa using parsed_size _ _ h.commitmentsOK
  have p : a.proofs.size = v.commitments.size := by
    rw [parsed_size _ _ h.pg]
    simpa [h.proofs] using parsed_size _ _ h.proofsOK
  rw [← h.lengths]
  constructor
  · rw [parsed_size _ _ h.cg,scan_upstream,← n,← Array.length_toList]
    exact (distinct_sizes _).1
  cases k <;> simp [Values.terms,count,p,Array.size_extract,Vector.size_toArray]
  decide

private theorem inputs_valid (k : Linear) (valid : l.Valid v)
    (h : BatchImages.Workspace.Ready (l.scratch v) v.capacity v.commitments.size)
    (bound : kept ≤ v.commitments.size) :
    let q := k.request l v kept
    q.data.Valid ∧ q.points.toNat % 8 = 0 ∧ q.data.Disjoint q.scratch ∧ q.data.Disjoint q.out := by
  have room := h.space
  have work (k : Linear) := h.usable (cellMsm v.commitments.size + 8)
    (37160 + 32 * count v.commitments.size kept k)
    (by unfold cellMsm cellData; omega) (by cases k <;> simp [cellMsm,cellData,count] <;> omega)
  have out (k : Linear) := h.usable k.result 144 (by cases k <;> decide)
    (by cases k <;> simp [result] <;> omega)
  have internal (off len : Nat) (align : off % 8 = 0) (k : Linear)
      (start : k.result + 144 ≤ off) (stop : off + 144*len ≤ cellMsm v.commitments.size)
      (fit : 8 + (cellMsm v.commitments.size + 8) + (37160 + 32*len) ≤ (l.scratch v).bytes) :
      let p := slot (l.scratch v) off (144*len)
      p.Valid ∧ p.base.toNat % 8 = 0 ∧
        p.Disjoint (slot (l.scratch v) (cellMsm v.commitments.size + 8) (37160 + 32*len)) ∧
        p.Disjoint (slot (l.scratch v) k.result 144) := by
    have u := h.usable off (144*len) align (by omega)
    exact ⟨u.valid,u.aligned,h.separate (by omega) fit,
      fun p hit => h.separate start (bl := 144*len) (by omega) p ⟨hit.2,hit.1⟩⟩
  cases k with
  | interpolant =>
    have fit : 589824 + 144*64 ≤ l.setup.bytes := by change _ ≤ 1198368; decide
    have free := (valid.stable .settings).1
    have inside := regionSlice_inside _ _ _ valid.settings fit
    refine ⟨regionSlice_valid _ _ _ valid.settings fit,?_,
      fun p hit => free p ⟨inside _ hit.1,(work .interpolant).inside p hit.2⟩,
      fun p hit => free p ⟨inside _ hit.1,(out .interpolant).inside p hit.2⟩⟩
    change (l.settings + 589824#64).toNat % 8 = 0
    have := valid.aligned
    rw [BitVec.toNat_add,show (589824#64).toNat = 589824 by decide]
    omega
  | commitments =>
    exact internal (278528 + 16*v.commitments.size) kept (by omega) .commitments
      (by simp [result]; omega) (by unfold cellMsm cellData; omega) (by unfold cellMsm cellData; omega)
  | proofs =>
    exact internal (278528 + 160*v.commitments.size) v.commitments.size (by omega) .proofs
      (by simp [result]; omega) (by unfold cellMsm cellData; omega) (by unfold cellMsm cellData; omega)
  | scaled =>
    exact internal (278528 + 160*v.commitments.size) v.commitments.size (by omega) .scaled
      (by simp [result]; omega) (by unfold cellMsm cellData; omega) (by unfold cellMsm cellData; omega)

theorem ready (k : Linear) (valid : l.Valid v) (space : BatchResult.required v.commitments.size ≤ v.capacity)
    (bound : kept ≤ v.commitments.size) :
    (k.request l v kept).Valid ∧ (k.request l v kept).Aligned := by
  have h := valid.workspace space
  have room := h.space
  have size := h.valid
  unfold Region.Valid at size
  let n := v.commitments.size
  let len := count n kept k
  have lenBound : len ≤ n + 64 := by
    cases k <;> simp [len,count,n]
    omega
  have fit : 8 + (cellMsm n + 8) + (37160 + 32*len) ≤ (l.scratch v).bytes := by
    unfold cellMsm cellData
    unfold n at *
    omega
  obtain ⟨p,aligned,free,apart⟩ := inputs_valid k valid h bound
  have limits : k.result + 144 ≤ cellMsm n ∧ weights n k + 32*len ≤ cellMsm n ∧
      (weights n k + 32*len ≤ k.result ∨ k.result + 144 ≤ weights n k) := by
    cases k <;> simp [result,weights,len,count,n,cellMsm,cellData] <;> omega
  obtain ⟨oc,sc,order⟩ := limits
  have s := h.usable (weights n k) (32*len) (by cases k <;> simp [weights] <;> omega) (by omega)
  have c := h.usable (cellMsm n) 8 (by unfold cellMsm cellData; omega) (by omega)
  have w := h.usable (cellMsm n + 8) (37160 + 32*len) (by unfold cellMsm cellData; omega) fit
  have o := h.usable k.result 144 (by cases k <;> decide) (by omega)
  refine ⟨⟨?_,?_,?_,p,s.valid,c.valid,w.valid,o.valid,?_,?_⟩,
    aligned,s.aligned,c.aligned,w.aligned,o.aligned⟩
  · change 144*len < 2^64
    omega
  · change 8 ≤ 37160 + 32*len
    omega
  · change 37160 + 32*len < 2^64
    omega
  · exact fun x hit => h.separate (a := k.result) (al := 144) (by omega) fit x ⟨hit.2,hit.1⟩
  · intro x shared writable
    rcases shared with hp | hs | hc <;> rcases writable with hw | ho
    · exact free x ⟨hp,hw⟩
    · exact apart x ⟨hp,ho⟩
    · exact h.separate (a := weights n k) (al := 32*len) (by omega) fit x ⟨hs,hw⟩
    · rcases order with so|os
      · exact h.separate so (bl := 144) (by omega) x ⟨hs,ho⟩
      · exact h.separate os (bl := 32*len) (by omega) x ⟨ho,hs⟩
    · exact h.separate (a := cellMsm n) (al := 8) (by omega) fit x ⟨hc,hw⟩
    · exact h.separate oc (bl := 8) (by omega) x ⟨ho,hc⟩

structure Stored (k : Linear) (l : Layout) (v : Input) (a : Values) (m : Arm64.Memory) : Prop where
  count : m.read64 (k.request l v a.points.size).count =
    BitVec.ofNat 64 (k.request l v a.points.size).n
  size : m.read64 (k.request l v a.points.size).work =
    BitVec.ofNat 64 (k.request l v a.points.size).size
  point : ∀ i (hi : i < (a.terms v k).1.size),
    HasPoint m (pointSlot (k.request l v a.points.size).data i) (a.terms v k).1[i]
  scalar : ∀ i (hi : i < (a.terms v k).2.size),
    Fft.cells (k.request l v a.points.size).table m i = encodeValue (a.terms v k).2[i]

theorem Stored.inputs (h : Stored k l v a m) (ok : Values.Valid v cs es ps a) :
    (k.request l v a.points.size).Inputs m := by
  obtain ⟨_,len,w⟩ := lengths ok k
  refine ⟨h.count,h.size,?_,?_,?_⟩
  · intro i hi
    exact (h.point i (hi.trans_eq len.symm)).canonical
  · intro i hi
    have p := h.point i (hi.trans_eq len.symm)
    rw [G1Fft.cells,p.value]
    exact p.curve
  · intro i hi
    rw [h.scalar i (hi.trans_eq w.symm)]
    exact encoded_canonical _

theorem Stored.arrays (h : Stored k l v a m) (ok : Values.Valid v cs es ps a) :
    let q := k.request l v a.points.size
    (q.src m).toArray = (a.terms v k).1 ∧ (q.xs m).toArray = (a.terms v k).2 := by
  obtain ⟨_,len,w⟩ := lengths ok k
  constructor
  · apply Array.ext (by rw [Vector.size_toArray,len]; rfl)
    intro i _ hi
    change ((k.request l v a.points.size).src m)[i]'(hi.trans_eq len) = _
    rw [G1Lincomb.Request.src,Vector.getElem_ofFn]
    exact (h.point i hi).value
  · apply Array.ext (by rw [Vector.size_toArray,w]; rfl)
    intro i _ hi
    change ((k.request l v a.points.size).xs m)[i]'(hi.trans_eq w) = _
    rw [G1Lincomb.Request.xs,Fft.values,Vector.getElem_ofFn]
    simp only [h.scalar i hi,decode_encodeValue]

theorem Stored.result (h : Stored k l v a m) (ok : Values.Valid v cs es ps a)
    {code : Address} (done : (k.request l v a.points.size).Result m t code) :
    code = 0 ∧ HasPoint t (slot (l.scratch v) k.result 144) (a.term v k) := by
  let n := Linear.count v.commitments.size a.points.size k
  have zero : code = 0 := done.2.2.1 (by
    change 8 + 32*n + 258*144 ≤ 37160 + 32*n
    omega)
  obtain ⟨p,eq,hp⟩ := done.2.1 zero
  have size : (k.request l v a.points.size).size = 37160 + 32 * (a.terms v k).1.size := by
    rw [(lengths ok k).2.1]
    rfl
  rw [(h.arrays ok).1,(h.arrays ok).2,size,ok.linear k] at eq
  cases eq
  exact ⟨zero,hp⟩

#print axioms Stored.inputs
#print axioms Stored.result
#print axioms lengths
#print axioms ready
end Crypto.Kzg.VerifyCellKzgProofBatch.Linear
