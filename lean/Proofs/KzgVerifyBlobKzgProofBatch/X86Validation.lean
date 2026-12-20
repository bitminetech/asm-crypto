import Proofs.KzgVerifyBlobKzgProofBatch.X86LoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.X86PointWrites
import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseWrites
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcJoin
import Proofs.KzgVerifyBlobKzgProofBatch.X86Continue
import Proofs.KzgVerifyBlobKzgProofBatch.RowOutcome

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 130000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)

open Crypto.HMACSHA256.X86_64 (rangeEvents)


open Crypto.Baseline (Address Region Authority)
variable {v : Input} {a : Batch} {p : Placement} {s : Cpu} {base : Address}
    {r : BlobRow} {i : Nat} {adx : Bool} {auth : Authority}

def testState (s : Cpu) := execute (test .validate) s
def backState (s : Cpu) := execute (back .validate) s

theorem Guard.current (h : Guard .validate p base r.index v.blobs.size adx auth s)
    (pre : Rows v r.scratch (Crypto.X86_64.byteView s.mem) r.index a)
    (valid : r.Valid) (count : r.count = v.blobs.size) (size : r.capacity = v.capacity) :
    Current v r (Crypto.X86_64.byteView (testState s).mem) a := by
  unfold testState
  rw [h.state.2.2.1]
  exact ⟨valid,count,size,pre⟩

theorem Guard.exit (h : Guard .validate p base i v.blobs.size adx auth s)
    {scratch : Region} (pre : Rows v scratch (Crypto.X86_64.byteView s.mem) i a)
    (done : v.blobs.size ≤ i) :
    let t := testState s
    t.rip = base + BitVec.ofNat 64 (x86Site .validate).stop ∧
    Rows v scratch (Crypto.X86_64.byteView t.mem) v.blobs.size a ∧
    Aligned v.blobs.size a ∧ reference v = (0,some (verdict v.setup a)) := by
  have eq := h.state.1
  rw [if_neg (Nat.not_lt.mpr done)] at eq
  refine ⟨eq,?_,pre.toPrefix.finished done⟩
  have sz := Nat.le_antisymm pre.bound done
  unfold testState
  rw [h.state.2.2.1,← sz]
  exact pre

theorem Guard.first (h : Guard .validate p base r.index r.count adx auth s)
    (commitments : Region) (lt : r.index < r.count)
    (src : s.regs.get .r12 = commitments.base)
    (dst : s.mem.readSize .q (s.regs.get .rsp + 0#64) = (r.point commitments false).array.base)
    (frame : Validate.Frame (r.point commitments false) (s.regs.get .rsp - 8#64))
    (ready : Crypto.Kzg.CellChallenge.X86_64.Ready auth (testState s) (PointArgs.ops false))
    (can : canonical (Dispatch.target p (PointArgs.call false) base) = true)
    (push : Crypto.HMACSHA256.X86_64.PermittedAccesses auth
      (execute (PointArgs.ops false) (testState s)) (Calls.call p (PointArgs.call false))
      (Calls.callPush (testState s))) :
    Validate.Start (r.point commitments false) p base adx auth (testState s) := by
  have row : index s = BitVec.ofNat 64 r.index := by
    have e : (index s).toNat = r.index := h.row
    simp [← e]
  have pos := h.state.1
  rw [if_pos lt,BitVec.add_assoc] at pos
  refine ⟨h.profile,pos,?_,h.entry,?_,ready,can,push,?_,?_,?_,?_⟩
  all_goals unfold testState
  all_goals rw [branch .validate s h.live h.canonicalPC]
  · exact h.code
  · exact h.live
  · exact row
  · exact src
  · exact dst
  · exact frame

theorem Back.rows (h : Back .validate p base i v.blobs.size adx auth s)
    {scratch : Region} (pre : Rows v scratch (Crypto.X86_64.byteView s.mem) (i+1) a)
    (ready : BatchImages.Workspace.Ready scratch v.capacity v.blobs.size)
    (valid : (⟨addr s,8⟩ : Region).Valid)
    (away : (⟨addr s,8⟩ : Region).Disjoint scratch) :
    let t := backState s
    t.rip = base + BitVec.ofNat 64 (x86Site .validate).offset ∧
    (index t).toNat = i+1 ∧
    Rows v scratch (Crypto.X86_64.byteView t.mem) (i+1) a := by
  have advanced := h.state pre.bound
  refine ⟨advanced.1,advanced.2.2.2,pre.keep ready ?_⟩
  intro j lt d q hit
  exact (h.frame scratch valid away).2 q
    ((Column.usable ready (lt.trans_le pre.bound) d).inside _ hit)

#print axioms Guard.current
#print axioms Guard.exit
#print axioms Guard.first
#print axioms Back.rows
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
