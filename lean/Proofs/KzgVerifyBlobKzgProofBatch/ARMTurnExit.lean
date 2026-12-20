import Proofs.KzgVerifyBlobKzgProofBatch.ARMActiveCalls

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : State}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : State} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {parent : Crypto.Baseline.BorrowScope}

theorem point_live {r : PointRow} {args body}
    (run : Validate.Stage r ctx.profile ctx.base s args body t) :
    t.status = .Running := by
  cases run with
  | call _ path => exact path.result.live

theorem Turn.exit (turn : Turn ctx v (l.buffers v) i s row u check)
    (d : Active ctx l v entry i (testState s)) :
    Active ctx l v entry i u ∧
    u.pc = ctx.base + BitVec.ofNat 64 (armFailure check).pc ∧ u.status = .Running := by
  cases turn.body with
  | commitment run _ _ =>
    exact ⟨d.point false run,run.post.1,point_live (ctx := ctx) run⟩
  | parse start _ run data _ =>
    exact ⟨d.parsed start run,(run.post data).1,run.parser.live⟩
  | proofPoint prep _ calculation run _ =>
    exact ⟨(d.evaluated prep calculation).point true run,run.post.1,point_live (ctx := ctx) run⟩

theorem Active.countBound (d : Active ctx l v entry i s) : v.blobs.size < 2^64 := by
  have h := d.valid.ready.enough
  change 2097152 + 8192 * v.blobs.size ≤ v.capacity at h
  have := d.space.valid.capacity
  omega

theorem Active.indices (d : Active ctx l v entry i s) :
    (s.readReg64 .x26).toNat = i ∧ (s.readReg64 .x25).toNat = v.blobs.size := by
  rw [d.index,d.tables.positions.count]
  have hi := d.lt.trans d.countBound
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt d.countBound,and_self]

#print axioms point_live
#print axioms Turn.exit
#print axioms Active.countBound
#print axioms Active.indices
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
