import Proofs.KzgVerifyCellKzgProofBatch.X86ParseState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3300000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {p : Prefix} {i : Nat} {r : Rows}

def following (r : Rows) (s : Cpu) := (Counter.increment r).out (gated r s)

structure Passage (c : Context) (r : Rows) (s : Cpu) : Prop where
  result : Return c r true s
  increment : Counter.At c (.increment r) (gated r s)

theorem Return.passage (h : Return c r true s) (row : r ≠ .commitments)
    {k : Crypto.BlsMillerLoop.Stack} (sp : s.regs.get .rsp = k.body)
    (dest : canonical (c.base + BitVec.ofNat 64 (site r).start) = true)
    (back : BackAllowed c k r) :
    Passage c r s := by
  have pc := h.position
  simp only [next,row,if_false,if_true] at pc
  obtain ⟨keep,mem,_⟩ := gate_frame r s
  have live := keep.2.2.2.2.2.2.2.trans h.live
  exact ⟨h,pc,Blocks.sameImage h.image mem,live,dest,back.grants pc (keep.1.trans sp) live dest⟩

theorem Passage.state (a : Passage c r s) (h : RowState l v t p i s) :
    RowState l v t p (i+1) (following r s) := a.increment.state (h.gate r)

theorem Passage.frame (a : Passage c r s) (h : RowState l v t p i s) :
    Layout.StackOnly (stack t) (byteView s.mem) (byteView (following r s).mem) := by
  have frame := (a.increment.changes (h.gate r)).1
  rw [(gate_frame r s).2.1] at frame
  exact frame

theorem Passage.cursor (a : Passage c r s) (h : RowState l v t p i s)
    (lt : i < v.commitments.size)
    (dest : canonical (c.base + BitVec.ofNat 64 (site r).stop) = true)
    (test : TestAllowed c (stack t) r) :
    Cursor c r (i+1) v.commitments.size (following r s) :=
  a.increment.cursor (h.gate r) lt dest test

theorem Passage.keep (a : Passage c r s) : Arrays.Keep s (following r s) :=
  (gate_frame r s).1.trans a.increment.effect.2.1

theorem Passage.paired (a : Passage c r s) (b : Passage c r t) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (following r s) ∧ Path c t log (following r t) ∧ log.length = 4 := by
  obtain ⟨head,l,g,n⟩ := a.result.paired b.result
  obtain ⟨tail,m,j,k⟩ := a.increment.paired b.increment
    ((gate_frame r s).1.1.trans (sp.trans (gate_frame r t).1.1.symm))
  refine ⟨_,l.append m,g.append j,?_⟩
  rw [List.length_append,n,k]
  rfl

#print axioms Return.passage
#print axioms Passage.frame
#print axioms Passage.cursor
#print axioms Passage.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
