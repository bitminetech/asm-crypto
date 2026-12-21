import Proofs.KzgVerifyCellKzgProofBatch.ARMParseState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3300000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
open Blocks (Context Installed Path)
open Arm64 (State)
open Table (Prefix)

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {p : Prefix} {i : Nat} {r : Rows}

def following (r : Rows) (s : State) := (Counter.increment r).out (gated r s)

structure Passage (c : Context) (r : Rows) (s : State) : Prop where
  result : Return c r true s
  increment : Counter.At c (.increment r) (gated r s)

theorem Return.passage (h : Return c r true s) (row : r ≠ .commitments) :
    Passage c r s := by
  have pc := h.position
  simp only [next,row,if_false,if_true] at pc
  obtain ⟨keep,mem,_⟩ := gate_frame r s
  have live := keep.2.2.2.2.2.2.2.2.2.trans h.live
  exact ⟨h,pc,Blocks.sameImage h.image mem,live⟩

theorem Passage.state (a : Passage c r s) (h : RowState l v t p i s) :
    RowState l v t p (i+1) (following r s) := a.increment.state (h.gate r)

theorem Passage.frame (a : Passage c r s) (h : RowState l v t p i s) :
    Layout.StackOnly (stack t) s.mem (following r s).mem := by
  have frame := (a.increment.changes (h.gate r)).1
  rw [(gate_frame r s).2.1] at frame
  exact frame

theorem Passage.cursor (a : Passage c r s) (h : RowState l v t p i s)
    (lt : i < v.commitments.size) :
    Cursor c r (i+1) v.commitments.size (following r s) :=
  a.increment.cursor (h.gate r) lt

theorem Passage.keep (a : Passage c r s) : Arrays.Keep s (following r s) :=
  (gate_frame r s).1.trans a.increment.effect.2.1

theorem Passage.paired (a : Passage c r s) (b : Passage c r t) (sp : s.sp = t.sp) :
    ∃ log, Path c s log (following r s) ∧ Path c t log (following r t) ∧ log.length = 3 := by
  obtain ⟨head,l,g,n⟩ := a.result.paired b.result sp
  obtain ⟨tail,m,j,k⟩ := a.increment.paired b.increment
    ((gate_frame r s).1.1.trans (sp.trans (gate_frame r t).1.1.symm))
  refine ⟨_,l.append m,g.append j,?_⟩
  rw [List.length_append,n,k]
  rfl

#print axioms Return.passage
#print axioms Passage.frame
#print axioms Passage.cursor
#print axioms Passage.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
