import Proofs.KzgVerifyCellKzgProofBatch.X86RowPassage

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Cells
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked)
open Parse (child target Start ParserGrant)
open Crypto.Kzg.BlobToPoly.X86_64 (CellVerifierSite SerialResult)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {y : CosetEvals}

structure Here (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (ys : List CosetEvals) (s : Cpu) : Prop where
  state : RowState l v t p ys.length s
  cursor : Cursor c .cells ys.length v.commitments.size s
  data : Checked l v p ys (byteView s.mem)

def beginCells (s : Cpu) := (Counter.restart false).out s

theorem Here.first (done : Commitments.Completed c l v t p s)
    (reset : Counter.At c (.restart false) s)
    (dest : canonical (c.base + 631#64) = true)
    (test : TestAllowed c (stack t) .cells) :
    Here c l v t p [] (beginCells s) := by
  have checked : Checked l v p [] (byteView s.mem) :=
    ⟨done.count,done.parsed,done.points,ReadRows.empty _ _,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  exact ⟨reset.state done.state,reset.cursor done.state (Nat.zero_le _) dest test,
    checked.frame done.state.table.room (reset.changes done.state).1⟩

theorem Here.test (h : Here c l v t p ys s) :
    RowState l v t p ys.length (tested .cells s) ∧
    Checked l v p ys (byteView (tested .cells s).mem) := by
  refine ⟨(h.state.test h.cursor).1,?_⟩
  rw [h.cursor.frame.2.1]
  exact h.data

theorem Here.done (h : Here c l v t p ys s) (ge : ¬ys.length < v.commitments.size) :
    ys.length = v.commitments.size ∧ v.cells.mapM cellToCosetEvals = .ok ys.toArray ∧
    (tested .cells s).rip = c.base + BitVec.ofNat 64 (site .cells).stop := by
  obtain ⟨size,ok⟩ := h.data.finished h.state.table.room.ready ge
  exact ⟨size,ok,by simpa only [if_neg ge] using h.cursor.position⟩

structure Invoke (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (ys : List CosetEvals) (s : Cpu) : Prop where
  here : Here c l v t p ys s
  lt : ys.length < v.commitments.size
  args : Body c .cells (tested .cells s)
  site : ParserGrant (target c.base) (child c (tested .cells s)) c.auth

theorem Invoke.start (h : Invoke c l v t p ys s) :
    Start c l v t (tested .cells s) ys.length p.keys.size :=
  ⟨h.args,h.here.test.1.bind,h.here.state.table.room.space,(h.here.state.test h.here.cursor).2⟩

theorem Invoke.valid (h : Invoke c l v t p ys s) : (CellRow.make l v ys.length).Valid :=
  CellRow.make_valid h.start.space.valid h.here.state.table.room.ready h.lt

#print axioms Here.first
#print axioms Here.test
#print axioms Here.done
#print axioms Invoke.start
#print axioms Invoke.valid
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Cells
