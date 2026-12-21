import Proofs.KzgVerifyCellKzgProofBatch.X86CellDone
import Proofs.KzgVerifyCellKzgProofBatch.ProofValues

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Proofs
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof validateKzgG1Point)
open ProofRows (Checked row)
open Validate (Start Segment target launch)
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open Crypto.KzgValidateG1.X86_64 (instructionBound)
open Crypto.BlsMillerLoop (Stack)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {y : KZGProof}

structure Here (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : Cpu) : Prop where
  state : RowState l v t p ps.length s
  cursor : Cursor c .proofs ps.length v.commitments.size s
  data : Checked l v p ys ps (byteView s.mem)

def beginProofs (s : Cpu) := (Counter.restart true).out s

theorem Here.first (done : Cells.Completed c l v t p ys s)
    (reset : Counter.At c (.restart true) s)
    (dest : canonical (c.base + 693#64) = true)
    (test : TestAllowed c (stack t) .proofs) :
    Here c l v t p ys [] (beginProofs s) := by
  have checked : Checked l v p ys [] (byteView s.mem) :=
    ⟨done.data,done.count,done.parsed,ReadRows.empty _ _,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  exact ⟨reset.state done.state,reset.cursor done.state (Nat.zero_le _) dest test,
    checked.frame done.state.table.room (reset.changes done.state).1⟩

theorem Here.test (h : Here c l v t p ys ps s) :
    RowState l v t p ps.length (tested .proofs s) ∧
    Checked l v p ys ps (byteView (tested .proofs s).mem) := by
  refine ⟨(h.state.test h.cursor).1,?_⟩
  rw [h.cursor.frame.2.1]
  exact h.data

theorem Here.done (h : Here c l v t p ys ps s) (ge : ¬ps.length < v.commitments.size) :
    ps.length = v.commitments.size ∧ Parsed v p.rows.toArray ys.toArray ps.toArray ∧
    (tested .proofs s).rip = c.base + BitVec.ofNat 64 (site .proofs).stop := by
  obtain ⟨size,ok⟩ := h.data.finished h.state.table.room.ready ge
  exact ⟨size,ok,by simpa only [if_neg ge] using h.cursor.position⟩

structure Invoke (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : Cpu) : Prop where
  here : Here c l v t p ys ps s
  lt : ps.length < v.commitments.size
  args : Body c .proofs (tested .proofs s)
  site : PointSite c.adx (target c.base) (launch (row l v ps.length) c (tested .proofs s)) c.auth

theorem Invoke.start (h : Invoke c l v t p ys ps s) :
    Start (row l v ps.length) c (tested .proofs s) :=
  Validate.start (proof := true) (m := p.keys.size) h.here.test.1.bind h.here.state.table.room.space
    (h.here.state.test h.here.cursor).2 h.args

theorem Invoke.valid (h : Invoke c l v t p ys ps s) : (row l v ps.length).Valid :=
  ProofRows.valid h.here.state.table.room h.lt

theorem Invoke.away (h : Invoke c l v t p ys ps s) :
    (⟨(tested .proofs s).regs.get .rsp - 8#64,8⟩ : Crypto.Baseline.Region).Disjoint
      (row l v ps.length).input := by
  rw [h.here.test.1.bind.sp]
  have space := h.here.state.table.room.space
  exact fun q hit => Validate.separate (proof := true) (k := ps.length) (m := 0)
    space q ⟨Stack.link_in space.room q hit.1,hit.2⟩

theorem Invoke.input (h : Invoke c l v t p ys ps s) :
    Crypto.BlsG1Uncompress.X86_64.callerEncoded (launch (row l v ps.length) c (tested .proofs s)) =
    v.proofs[ps.length]'(h.lt.trans_eq h.here.state.table.room.ready.proofs.symm) := by
  rw [h.start.bytes h.valid h.away]
  exact PointRow.input_bytes h.here.test.1.table.data h.here.state.table.room.ready true h.lt 0

#print axioms Here.first
#print axioms Here.test
#print axioms Here.done
#print axioms Invoke.start
#print axioms Invoke.valid
#print axioms Invoke.input
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Proofs
