import Proofs.KzgVerifyBlobKzgProofBatch.X86ActiveCalls

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : Cpu} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {parent : Crypto.Baseline.BorrowScope}

theorem point_live {r : PointRow} {args body}
    (run : Validate.Stage r ctx.profile ctx.base ctx.adx ctx.auth s args body t) :
    t.ms = none := by
  cases run with
  | call _ _ _ _ path => exact path.result.abi.live

theorem Turn.exit (turn : Turn ctx v (l.buffers v) i s row u check)
    (d : Active ctx l v entry i (testState s)) :
    Active ctx l v entry i u ∧
    u.rip = ctx.base + BitVec.ofNat 64 (x86Failure check).pc ∧ u.ms = none := by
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
    (Loops.index s).toNat = i ∧ (s.regs.get .r13).toNat = v.blobs.size := by
  rw [d.index,d.tables.positions.count]
  have hi := d.lt.trans d.countBound
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt d.countBound,and_self]

theorem Active.counter (d : Active ctx l v entry i s) :
    (⟨Loops.addr s,8⟩ : Region).Valid ∧
    (⟨Loops.addr s,8⟩ : Region).Disjoint (l.scratch v) := by
  have split := Initialize.split d.space.room
  have inside := regionSlice_inside _ 80 8 split.localValid (by decide : 80+8 ≤ 104)
  rw [Loops.addr,d.body]
  exact ⟨regionSlice_valid _ 80 8 split.localValid (by decide : 80+8 ≤ 104),
    fun q hit => d.space.scratch q ⟨split.localIn q (inside q hit.1),hit.2⟩⟩

#print axioms Active.counter
#print axioms point_live
#print axioms Turn.exit
#print axioms Active.countBound
#print axioms Active.indices
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
