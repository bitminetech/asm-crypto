import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecisionJourney
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSuccessRestore

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : CPU}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : CPU} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {parent : Crypto.Baseline.BorrowScope}
open Initialize (Route Early)
open Initial (records)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
variable {rom : Rom} {time : Nat} {e : Records.Events} {z : CPU} {ticks : Nat → Nat}

open Transcript (Constants work)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)


variable {log : Initial.Trace} {tr : Decision.Trace} {f : CPU}

theorem ToSeed.bound (d : ToSeed parent ctx l v time entry e log a u)
    (space : Caller.Space l v (frame entry)) (ptr : ctx.stack = (frame entry).child) :
    log.steps ≤ Initial.limit parent ctx (l.buffers v) v.blobs.size := by
  have stack : u.reg 2 = ctx.stack := by
    rw [d.current.stack,ptr]
    simp [Initialize.frame,Crypto.BlsMillerLoop.Stack.child]
  have run := d.run
  have valid := d.valid
  cases run with
  | accepted checked rows ref challenge =>
    have cost := challenge.bound valid space.valid.extent
    rw [← challenge.result.2.1,stack] at cost
    exact Nat.add_le_add checked.fromZero cost

structure ExitGrant (ctx : Records.Context) (s : CPU) : Prop extends Records.Installed ctx s where
  grants : Crypto.AES128CTR.RISCV64.DataGrants (Success.ops.map Reject.lower) s


theorem ToReturn.exit (d : ToReturn parent ctx rom l v time entry e log a u tr z)
    (g : ExitGrant (records ctx parent) z) : Success.Start (records ctx parent) z := by
  have pc := (d.run.result d.seed.valid.ready).1
  exact ⟨pc,g.profile,g.code,g.entry,g.grants⟩

#print axioms ToSeed.bound
#print axioms ToReturn.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
