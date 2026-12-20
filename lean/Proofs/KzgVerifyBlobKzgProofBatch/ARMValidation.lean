import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointWrites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseWrites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcJoin
import Proofs.KzgVerifyBlobKzgProofBatch.ARMContinue
import Proofs.KzgVerifyBlobKzgProofBatch.RowOutcome

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 130000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.ARM64.Linked (LinkedExecution)




open Crypto.Baseline (Address Region Authority)
variable {v : Input} {a : Batch} {p : Placement} {s : State} {base : Address}
    {r : BlobRow} {i : Nat}

def testState (s : State) := runDecoded (test .validate) s
def backState (s : State) := runDecoded (back .validate) s

theorem Guard.current (h : Guard .validate p base r.index v.blobs.size s)
    (pre : Rows v r.scratch s.mem r.index a)
    (valid : r.Valid) (count : r.count = v.blobs.size) (size : r.capacity = v.capacity) :
    Current v r (testState s).mem a := by
  unfold testState
  rw [h.state.2.2.1]
  exact ⟨valid,count,size,pre⟩

theorem Guard.exit (h : Guard .validate p base i v.blobs.size s)
    {scratch : Region} (pre : Rows v scratch s.mem i a)
    (done : v.blobs.size ≤ i) :
    let t := testState s
    t.pc = base + BitVec.ofNat 64 (armSite .validate).stop ∧
    Rows v scratch t.mem v.blobs.size a ∧
    Aligned v.blobs.size a ∧ reference v = (0,some (verdict v.setup a)) := by
  have eq := h.state.1
  rw [if_neg (Nat.not_lt.mpr done)] at eq
  refine ⟨eq,?_,pre.toPrefix.finished done⟩
  have sz := Nat.le_antisymm pre.bound done
  unfold testState
  rw [h.state.2.2.1,← sz]
  exact pre

theorem Guard.first (h : Guard .validate p base r.index r.count s)
    (commitments : Region) (lt : r.index < r.count)
    (src : s.readReg64 .x21 = commitments.base)
    (dst : s.mem.read64 (s.sp+0#64) = (r.point commitments false).array.base)
    (frame : Validate.Frame (r.point commitments false) (s.sp))
    (read : PointArgs.Readable false s) :
    Validate.Start (r.point commitments false) p base (testState s) := by
  have row : s.readReg64 .x26 = BitVec.ofNat 64 r.index := by
    have e : (s.readReg64 .x26).toNat = r.index := h.row
    simp [← e]
  have pos := h.state.1
  rw [if_pos lt,BitVec.add_assoc] at pos
  refine ⟨h.profile,pos,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold testState
  all_goals rw [branch .validate s]
  · exact h.code
  · exact h.live
  · exact read
  · exact row
  · exact src
  · exact dst
  · exact frame

theorem Back.rows (h : Back .validate p base i v.blobs.size s)
    {scratch : Region} (pre : Rows v scratch s.mem (i+1) a)
    (ready : BatchImages.Workspace.Ready scratch v.capacity v.blobs.size) :
    let t := backState s
    t.pc = base + BitVec.ofNat 64 (armSite .validate).offset ∧
    (t.readReg64 .x26).toNat = i+1 ∧
    Rows v scratch t.mem (i+1) a := by
  have advanced := h.state pre.bound
  refine ⟨advanced.1,advanced.2.2.2,pre.keep ready ?_⟩
  intro j lt d q hit
  exact (h.frame scratch).2 q
    ((Column.usable ready (lt.trans_le pre.bound) d).inside _ hit)

#print axioms Guard.current
#print axioms Guard.exit
#print axioms Guard.first
#print axioms Back.rows
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops
