import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointWrites
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseWrites
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcJoin
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVContinue
import Proofs.KzgVerifyBlobKzgProofBatch.RowOutcome

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (Region)


open Crypto.Baseline (Address Region Authority)
variable {v : Input} {a : Batch} {p : Placement} {s : CPU} {base : Address}
    {r : BlobRow} {i : Nat}

def testState (s : CPU) := execute (test .validate) s
def backState (s : CPU) := execute (back .validate) s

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
    t.pc = base + BitVec.ofNat 64 (rvSite .validate).stop ∧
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
    (src : s.reg 19 = commitments.base)
    (dst : s.reg 25 = (r.point commitments false).array.base)
    (frame : Validate.Frame (r.point commitments false) (s.reg 2#5)) :
    Validate.Start (r.point commitments false) p base (testState s) := by
  have row : s.reg 24 = BitVec.ofNat 64 r.index := by
    have e : (s.reg 24).toNat = r.index := h.row
    simp [← e]
  have pos := h.state.1
  rw [if_pos lt,BitVec.add_assoc] at pos
  refine ⟨h.profile,pos,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold testState
  all_goals rw [branch .validate s]
  · exact h.code.bytes
  · exact ⟨h.entry.align,h.entry.executable⟩
  · exact row
  · exact src
  · exact dst
  · exact frame

theorem Back.rows (h : Back .validate p base i v.blobs.size s)
    {scratch : Region} (pre : Rows v scratch s.mem (i+1) a)
    (_ready : BatchImages.Workspace.Ready scratch v.capacity v.blobs.size) :
    let t := backState s
    t.pc = base + BitVec.ofNat 64 (rvSite .validate).offset ∧
    (t.reg 24).toNat = i+1 ∧
    Rows v scratch t.mem (i+1) a := by
  have advanced := h.state pre.bound
  refine ⟨advanced.1,advanced.2.2.2,?_⟩
  unfold backState
  rw [advance]
  exact pre

#print axioms Guard.current
#print axioms Guard.exit
#print axioms Guard.first
#print axioms Back.rows
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
