import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.Kzg.CellChallenge (Entry EncodedRequest Geometry scratchWord scratchBytes)

variable {b : Buffers} {q : Request} {m n : Memory}

theorem Prepared.counts (a : b.Prepared q m) :
    m.read64 b.request.base = BitVec.ofNat 64 q.m ∧
    m.read64 (b.request.base + 16#64) = BitVec.ofNat 64 q.n := by
  have first := a.header 0
  change m.read64 (b.request.base + 0#64) = BitVec.ofNat 64 q.m at first
  rw [BitVec.add_zero] at first
  exact ⟨first,a.header 2⟩

theorem field_base (b : Buffers) : b.request.base + 64#64 = b.field.base := by
  change b.scratch.base + 8#64 + 64#64 = b.scratch.base + 72#64
  rw [BitVec.add_assoc]
  rfl

theorem table_base (b : Buffers) (m : Nat) : b.request.base + 2288#64 = (b.table m).base := by
  change b.scratch.base + 8#64 + 2288#64 = b.scratch.base + 2296#64
  rw [BitVec.add_assoc]
  rfl

theorem scaled_work (b : Buffers) (m n : Nat) :
    b.request.base + BitVec.ofNat 64 m * 8#64 + 2288#64 = (b.work m n).base := by
  simp only [request,work,regionSlice,BitVec.ofNat_add,BitVec.ofNat_mul]
  bv_omega

theorem shifted_work (b : Buffers) (m n : Nat) :
    b.request.base + 2288#64 + (BitVec.ofNat 64 m <<< 3) = (b.work m n).base := by
  rw [← scaled_work,BitVec.shiftLeft_eq_mul_twoPow]
  bv_omega

def sized (b : Buffers) (q : Request) (m : Memory) :=
  m.write64 (b.work q.m q.n).base (scratchWord (BitVec.ofNat 64 q.m) (BitVec.ofNat 64 q.n))

theorem Ready.header_away (r : b.Ready q) :
    (b.request.Disjoint (b.workHead q.m)) ∧ (b.table q.m).Disjoint (b.workHead q.m) := by
  have fit := workspace_fits q _ r.capacity
  unfold CellChallenge.scratchBytes at fit
  constructor <;> exact regionSlices_disjoint _ _ _ _ _ r.scratch (by omega) (by omega)

theorem Ready.store (r : b.Ready q) (p : b.Payload q m) (a : b.Prepared q m) :
    b.Payload q (b.sized q m) ∧ b.Prepared q (b.sized q m) := by
  obtain ⟨v,_,inside⟩ := r.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [localReads]))
  have keep (x : Region) (disjoint : x.Disjoint (b.workHead q.m)) : Same m (b.sized q m) x :=
    write_away m _ _ v (fun z hz => disjoint z hz.symm)
  refine ⟨p.transport r.toValid (fun x hit => keep x ?_),
    a.transport r (keep _ r.header_away.1) (keep _ r.header_away.2)⟩
  exact fun z hz => (r.independent x hit).1 z ⟨inside z hz.2,hz.1⟩

/-- The exact child-facing registers and memory after installing the nested
header. The outer scratch extent is independent of the inner extent. -/
structure HashCall (b : Buffers) (q : Request) (m n : Memory)
    (req workPtr result : Address) : Prop where
  requestPtr : req = b.request.base
  scratchPtr : workPtr = (b.work q.m q.n).base
  resultPtr : result = b.field.base
  memory : n = b.sized q m

theorem HashCall.launch {req workPtr result : Address}
    (call : b.HashCall q m n req workPtr result)
    (ready : b.Ready q) (accepted : Accepted q) (p : b.Payload q m) (a : b.Prepared q m)
    {code : List Region} {stack : Region} (env : b.Boundary q.m code stack)
    (limit : 48 + 48 * q.m + 2112 * q.n < 2^61) :
    ∃ es : Array Entry, es.size = q.n ∧ req = (b.layout q.m es.size).base ∧
      EncodedRequest n ⟨q.commitments,es⟩ (b.layout q.m es.size) ∧
      Geometry ⟨q.commitments,es⟩ (b.layout q.m es.size) code result (workPtr + 8#64) stack ∧
      (⟨workPtr,scratchBytes q.m es.size⟩ : Region).Valid ∧
      (n.read64 workPtr).toNat = scratchBytes q.m es.size ∧
      reference b.scratch.bytes q =
        (0,some (FrToBytes.referenceBytes (CellChallenge.referenceBytes q.commitments es))) := by
  obtain ⟨raw,prepared⟩ := ready.store p a
  obtain ⟨es,sz,encoded,geometry,eq⟩ := accepted.launch ready env limit raw prepared
  rw [call.memory,call.scratchPtr,call.resultPtr]
  refine ⟨es,sz,call.requestPtr,encoded,geometry,?_,?_,eq⟩
  · rw [sz]
    exact (ready.inside (b.work q.m q.n) (by simp)).1
  · rw [sz,sized,stored,CellChallenge.scratch_exact q.m q.n limit]

#print axioms Ready.store
#print axioms HashCall.launch
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers
