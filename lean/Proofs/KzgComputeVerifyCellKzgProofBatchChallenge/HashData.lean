import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Temporary

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open Crypto.Baseline (Address Region)
open Crypto.Kzg.CellChallenge (Entry EncodedRequest Geometry scratchBytes)
open Crypto.Kzg.ComputeChallenge (Delegated)
open EthLib.Cryptography.Kzg (cellToCosetEvals)
open Arm64 (Memory)

variable {b : Buffers} {q : Request} {es : Array Entry} {m n : Memory}
  {stack frame : Region} {code : List Region} {fixed : Region → Prop}

/-- The same packed entries are used for both runs even if their scratch
bytes, environment steps, or initial stack contents differ. -/
structure Transcript (b : Buffers) (q : Request) (es : Array Entry) : Prop where
  ready : b.Ready q
  size : es.size = q.n
  bounded : 48 + 48 * q.m + 2112 * es.size < 2^61
  encoding : ∀ {mem}, b.Payload q mem → b.Prepared q mem →
    EncodedRequest mem ⟨q.commitments,es⟩ (b.layout q.m es.size)
  result : reference b.scratch.bytes q =
    (0,some (FrToBytes.referenceBytes (CellChallenge.referenceBytes q.commitments es)))

theorem Accepted.transcript (h : Accepted q) (ready : b.Ready q)
    (limit : 48 + 48 * q.m + 2112 * q.n < 2^61) :
    ∃ es, Transcript b q es := by
  obtain ⟨vs,ok⟩ := cells_complete _ h.cells.valid
  obtain ⟨es,packed⟩ := pack q ready.lengths _ ok
  refine ⟨es,ready,packed.size,by rwa [packed.size],fun raw header =>
    Buffers.encoded raw header packed,?_⟩
  have checks : Validation q 0 :=
    .accepted ready.lengths h.commitments.valid h.indices.valid h.checked h.proofs.valid
  rw [validation_result ready.capacity checks,if_pos rfl,success q vs es ok packed]

namespace Transcript

variable {req work out : Address}

structure Loaded (b : Buffers) (q : Request) (es : Array Entry) (mem : Memory)
    (req work out : Address) : Prop extends Transcript b q es where
  requestPtr : req = b.request.base
  scratchPtr : work = (b.work q.m q.n).base
  resultPtr : out = b.field.base
  raw : b.Payload q mem
  prepared : b.Prepared q mem
  count : (mem.read64 work).toNat = scratchBytes q.m es.size

theorem load (h : Transcript b q es) (call : b.HashCall q m n req work out)
    (p : b.Payload q m) (a : b.Prepared q m) : Loaded b q es n req work out := by
  obtain ⟨raw,prepared⟩ := h.ready.store p a
  rw [call.memory]
  refine ⟨h,call.requestPtr,call.scratchPtr,call.resultPtr,raw,prepared,?_⟩
  have limit := h.bounded
  rw [h.size] at limit
  rw [h.size,call.scratchPtr,Buffers.sized,stored,CellChallenge.scratch_exact q.m q.n limit]

namespace Loaded
variable (h : Loaded b q es m req work out)
include h

theorem encoded : EncodedRequest m ⟨q.commitments,es⟩ (b.layout q.m es.size) :=
  h.encoding h.raw h.prepared

theorem fit : (⟨work,scratchBytes q.m es.size⟩ : Region).Valid ∧
    8 ≤ scratchBytes q.m es.size := by
  rw [h.scratchPtr,h.size]
  refine ⟨(h.ready.inside (b.work q.m q.n) (by simp)).1,?_⟩
  rw [CellChallenge.scratch_size]
  omega

theorem geometry (space : Allocation b q stack fixed)
    (child : Nested b q stack fixed frame code) :
    Geometry ⟨q.commitments,es⟩ (b.layout q.m es.size) code out (work + 8#64) frame := by
  rw [h.resultPtr,h.scratchPtr]
  exact h.ready.geometry (space.boundary child) es h.size (h.size ▸ h.bounded)

theorem grants (child : Nested b q stack fixed frame code) :
    Delegated (ownership b stack fixed)
      (CellChallenge.scope (args := ⟨q.commitments,es⟩) (b.layout q.m es.size)
        code out (work + 8#64) frame) := by
  rw [h.resultPtr,h.scratchPtr]
  exact h.ready.hashDelegated child es h.size

theorem transport (kept : b.Stable q m n) (head : Same m n (b.workHead q.m)) :
    Loaded b q es n req work out := by
  obtain ⟨raw,_,prepared⟩ := kept.transport h.ready h.raw
  refine ⟨h.toTranscript,h.requestPtr,h.scratchPtr,h.resultPtr,raw,prepared h.prepared,?_⟩
  have valid := (h.ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))).1
  have first : n.read64 work = m.read64 work := by
    rw [h.scratchPtr]
    exact head.first valid (Nat.le_refl _)
  rw [first,h.count]

#print axioms Accepted.transcript
#print axioms load
#print axioms geometry
#print axioms grants
#print axioms transport
end Loaded
end Transcript
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
