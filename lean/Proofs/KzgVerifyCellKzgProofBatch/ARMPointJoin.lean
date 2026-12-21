import Proofs.KzgVerifyCellKzgProofBatch.ARMRowState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64
open Entrance.Blocks (Context)
open Entrance.Rows
open Entrance (stack)
open Arm64 (State)
open Table (Prefix)
open PointRow (make)
open EthLib.Cryptography.Kzg (KZGCommitment)

variable {c : Context} {l : Layout} {v : Input} {s t u : State} {p : Prefix}
  {key : KZGCommitment} {i d : Nat} {proof : Bool}

namespace Validate

theorem Segment.stable {args body}
    (walk : Segment (make l v proof i d) c s args body u)
    (h : Start (make l v proof i d) c s)
    (st : RowState l v t p i s) (ok : (make l v proof i d).Valid) :
    RowState l v t p i u := by
  exact st.frame (walk.saved h).1 (walk.impact h st.bind.sp) ok (walk.saved h).2.1

open Entrance.Search

theorem Segment.positioned {args body}
    (walk : Segment (make l v false p.size p.keys.size) c s args body u)
    (h : Start (make l v false p.size p.keys.size) c s) (st : RowState l v t p p.size s)
    (lt : p.size < v.commitments.size) (bytes : v.commitments[p.size] = key.bytes)
    (gate : Return c .commitments true u)
    (align : u.spAligned = true) (write : u.mem.canWrite (Block.addr u) 8 = true) :
    Positioned c l v (Entrance.stack t) p key u ∧
    RowState l v t p p.size u := by
  have valid := PointRow.make_valid st.table.room.space.valid st.table.room.ready false lt p.sizes.1
  have next := walk.stable h st valid
  exact ⟨⟨gate,next.table,lt,bytes,next.bind.sp,next.idx,(walk.saved h).2.2 rfl,align,write⟩,next⟩

end Validate

namespace Entrance.Search

theorem Continue.nextRow (h : Continue c l v (Entrance.stack t) p key s)
    (st : RowState l v t p p.size s) :
    RowState l v t (p.push key) (p.push key).size (resumed p.keys key s) ∧
    Rows.Cursor c .commitments (p.push key).size v.commitments.size (resumed p.keys key s) := by
  have cur := h.cursor st.size
  obtain ⟨_,_,data,idx⟩ := h.effect
  exact ⟨⟨data,h.bindings st.bind,idx,cur.size⟩,cur⟩

end Entrance.Search

#print axioms Validate.Segment.stable
#print axioms Validate.Segment.positioned
#print axioms Entrance.Search.Continue.nextRow
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64
