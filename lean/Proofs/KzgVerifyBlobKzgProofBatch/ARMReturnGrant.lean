import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecisionJourney
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSuccessRestore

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
open Initialize (Route Early)
open Initial (records)
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
variable {rom : Rom} {time : Nat} {e : Records.Events} {z : State}

open Transcript (Constants work)
open Crypto.KzgVerifyBlobKzgProofBatch.Image


variable {log : Initial.Trace} {tr : Decision.Trace} {f : State}

theorem ToSeed.bound (d : ToSeed parent ctx l v time entry e log a u)
    (space : Caller.Space l v (frame entry)) (ptr : ctx.stack = (frame entry).child) :
    log.steps ≤ Initial.limit parent ctx (l.buffers v) v.blobs.size := by
  have stack : u.sp = ctx.stack := by
    rw [d.current.stack,ptr]
    simp [Initialize.frame,Crypto.BlsMillerLoop.Stack.child]
  have run := d.run
  have valid := d.valid
  cases run with
  | accepted checked rows ref challenge =>
    have cost := challenge.bound valid space.valid.extent
    rw [← challenge.result.2.1,stack] at cost
    exact Nat.add_le_add checked.fromZero cost

structure ExitGrant (ctx : Records.Context) (s : State) : Prop extends Records.Installed ctx s where
  read : Reject.Readable s


theorem ToReturn.link (d : ToReturn parent ctx rom l v time entry e log a u tr z) (p : DecisionPlan parent ctx rom l v time entry) :
    z.mem.read64 (Crypto.Kzg.BatchImages.ARM64.frameBase .blob z + 8#64) =
      entry.readReg64 .lr := by
  have word := Caller.savedWord d.published.saved
    (Initialize.split p.challenge.validation.setup.space.room).savedValid
  have eq : Crypto.Kzg.BatchImages.ARM64.frameBase .blob z = entry.sp - 96#64 := by
    change z.sp + 80#64 = entry.sp - 96#64
    rw [d.stack]
    change entry.sp - 176#64 - 0#64 + 80#64 = _
    bv_omega
  rw [eq]
  exact (word 8 (by decide)).trans (Entrance.savedLink entry)

theorem ToReturn.exit (d : ToReturn parent ctx rom l v time entry e log a u tr z)
    (g : ExitGrant (records ctx parent) z) : Success.Start (records ctx parent) z := by
  have pc := (d.run.result d.seed.valid.ready).1
  exact ⟨pc,g.profile,g.code,d.live,g.read⟩

#print axioms ToSeed.bound
#print axioms ToReturn.link
#print axioms ToReturn.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
