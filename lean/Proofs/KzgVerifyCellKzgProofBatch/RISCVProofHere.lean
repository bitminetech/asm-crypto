import Proofs.KzgVerifyCellKzgProofBatch.RISCVCellDone
import Proofs.KzgVerifyCellKzgProofBatch.ProofValues

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Proofs
open Entrance.Blocks (Context Installed Path)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof validateKzgG1Point)
open ProofRows (Checked row)
open Validate (Start Segment target launch after)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.KzgValidateG1.RISCV64 (instructionBound scopeAt Event)
open Crypto.BlsMillerLoop (Stack)
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.RISCV64.SailPort

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {y : KZGProof}

structure Here (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : CPU) : Prop where
  state : RowState l v t p ps.length s
  cursor : Cursor c .proofs ps.length v.commitments.size s
  data : Checked l v p ys ps s.mem

def beginProofs (s : CPU) := (Counter.restart true).out s

theorem Here.first (done : Cells.Completed c l v t p ys s)
    (reset : Counter.At c (.restart true) s) :
    Here c l v t p ys [] (beginProofs s) := by
  have checked : Checked l v p ys [] s.mem :=
    ⟨done.data,done.count,done.parsed,ReadRows.empty _ _,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  exact ⟨reset.state done.state,reset.cursor done.state (Nat.zero_le _) ⟨rfl,trivial⟩,
    checked.frame done.state.table.room (reset.changes done.state).1⟩

theorem Here.test (h : Here c l v t p ys ps s) :
    RowState l v t p ps.length (tested .proofs s) ∧
    Checked l v p ys ps (tested .proofs s).mem := by
  refine ⟨(h.state.test h.cursor).1,?_⟩
  rw [h.cursor.frame.2.1]
  exact h.data

theorem Here.done (h : Here c l v t p ys ps s) (ge : ¬ps.length < v.commitments.size) :
    ps.length = v.commitments.size ∧ Parsed v p.rows.toArray ys.toArray ps.toArray ∧
    (tested .proofs s).pc = c.base + BitVec.ofNat 64 (site .proofs).stop := by
  obtain ⟨size,ok⟩ := h.data.finished h.state.table.room.ready ge
  exact ⟨size,ok,by simpa only [if_neg ge] using h.cursor.position⟩

structure Invoke (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : CPU) : Prop where
  here : Here c l v t p ys ps s
  lt : ps.length < v.commitments.size
  args : Body c .proofs (tested .proofs s)
  site : PointSite (target c.base) (launch (row l v ps.length) c (tested .proofs s))

theorem Invoke.start (h : Invoke c l v t p ys ps s) :
    Start (row l v ps.length) c (tested .proofs s) :=
  Validate.start (proof := true) (m := p.keys.size) h.here.test.1.bind h.here.state.table.room.space
    (h.here.state.test h.here.cursor).2 h.args

theorem Invoke.valid (h : Invoke c l v t p ys ps s) : (row l v ps.length).Valid :=
  ProofRows.valid h.here.state.table.room h.lt

theorem Invoke.input (h : Invoke c l v t p ys ps s) :
    Crypto.BlsG1Uncompress.RISCV64.callerBytes (launch (row l v ps.length) c (tested .proofs s)) =
    v.proofs[ps.length]'(h.lt.trans_eq h.here.state.table.room.ready.proofs.symm) := by
  rw [h.start.bytes]
  exact PointRow.input_bytes h.here.test.1.table.data h.here.state.table.room.ready true h.lt 0

#print axioms Here.first
#print axioms Here.test
#print axioms Here.done
#print axioms Invoke.start
#print axioms Invoke.valid
#print axioms Invoke.input
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Proofs
