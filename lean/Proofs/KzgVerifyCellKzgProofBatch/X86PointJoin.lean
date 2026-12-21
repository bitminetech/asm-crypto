import Proofs.KzgVerifyCellKzgProofBatch.X86RowState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64
open Entrance.Blocks (Context)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open PointRow (make)
open EthLib.Cryptography.Kzg (KZGCommitment)

variable {c : Context} {l : Layout} {v : Input} {s t u : Cpu} {p : Prefix}
  {key : KZGCommitment} {i d : Nat} {proof : Bool}

namespace Validate

theorem Segment.stable {args body}
    (walk : Segment (make l v proof i d) c s args body u)
    (h : Start (make l v proof i d) c s)
    (st : RowState l v t p i s) (ok : (make l v proof i d).Valid) :
    RowState l v t p i u := by
  exact st.frame (walk.saved h) (walk.impact h st.bind.sp) ok

open Entrance.Search

theorem Segment.positioned {args body}
    (walk : Segment (make l v false p.size p.keys.size) c s args body u)
    (h : Start (make l v false p.size p.keys.size) c s) (st : RowState l v t p p.size s)
    (lt : p.size < v.commitments.size) (bytes : v.commitments[p.size] = key.bytes)
    (gate : Return c .commitments true u)
    (multiply : Crypto.HMACSHA256.X86_64.PermittedAccesses c.auth (gated .commitments u)
      Spill.multiply (Spill.operand (gated .commitments u)))
    (clear : Block.Allowed c .reset (passed u)) :
    Positioned c l v (Entrance.stack t) p key u ∧
    RowState l v t p p.size u := by
  have valid := PointRow.make_valid st.table.room.space.valid st.table.room.ready false lt p.sizes.1
  have next := walk.stable h st valid
  exact ⟨⟨gate,next.table,lt,bytes,next.bind.sp,next.idx,next.bind.keys,multiply,clear⟩,next⟩

end Validate

namespace Entrance.Search

theorem Continue.nextRow (h : Continue c l v (Entrance.stack t) p key s)
    (st : RowState l v t p p.size s)
    (target : canonical (c.base + 565#64) = true)
    (rights : Grants c .commitments .test (resumed p.keys key s)) :
    RowState l v t (p.push key) (p.push key).size (resumed p.keys key s) ∧
    Rows.Cursor c .commitments (p.push key).size v.commitments.size (resumed p.keys key s) := by
  have cur := h.cursor st.size target rights
  obtain ⟨_,_,data,idx⟩ := h.effect
  exact ⟨⟨data,h.bindings st.bind,idx,cur.size⟩,cur⟩

end Entrance.Search

#print axioms Validate.Segment.stable
#print axioms Validate.Segment.positioned
#print axioms Entrance.Search.Continue.nextRow
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64
