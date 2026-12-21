import Proofs.KzgVerifyBlobKzgProofBatch.X86DecisionJourney
import Proofs.KzgVerifyBlobKzgProofBatch.X86SuccessRestore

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
open Initialize (Route Early)
open Initial (records)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
variable {rom : Rom} {time : Nat} {e : Records.Events} {z : Cpu}

open Transcript (Constants work)
open Crypto.KzgVerifyBlobKzgProofBatch.Image


variable {log : Initial.Trace} {tr : Decision.Trace} {f : Cpu}

theorem ToSeed.bound (d : ToSeed parent ctx l v time entry e log a u)
    (space : Caller.Space l v (frame entry)) (ptr : ctx.stack = (frame entry).child) :
    log.steps ≤ Initial.limit parent ctx (l.buffers v) v.blobs.size := by
  have stack : PointArgs.sp u = ctx.stack + 8#64 := by
    change u.regs.get .rsp = _
    rw [d.current.stack,ptr]
    unfold Crypto.BlsMillerLoop.Stack.child Initialize.frame
    dsimp
    bv_omega
  have run := d.run
  have valid := d.valid
  cases run with
  | accepted checked rows ref challenge =>
    have cost := challenge.bound valid space.valid.extent
    rw [← challenge.result.2.1,stack] at cost
    exact Nat.add_le_add checked.fromZero cost

structure ExitGrant (ctx : Records.Context) (s : Cpu) : Prop extends Records.Installed ctx s where
  grants : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s Success.ops

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

theorem ToReturn.link (d : ToReturn parent ctx rom l v time entry e log a u tr z) (p : DecisionPlan parent ctx rom l v time entry) :
    (Crypto.X86_64.byteView z.mem).read64 (entry.regs.get .rsp) =
      (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory entry 6)).read64 (entry.regs.get .rsp) :=
  d.published.returnWord p.challenge.validation.setup.space.room p.challenge.held rfl
    p.challenge.validation.slot

theorem ToReturn.exit (d : ToReturn parent ctx rom l v time entry e log a u tr z) (p : DecisionPlan parent ctx rom l v time entry)
    (g : ExitGrant (records ctx parent) z) : Success.Start (records ctx parent) z := by
  have pc := (d.run.result d.seed.valid.ready).1
  refine ⟨pc,g.profile,g.code,g.entry,d.live,g.grants,?_⟩
  have eq : z.regs.get .rsp + 104#64 + 48#64 = entry.regs.get .rsp := by
    rw [d.stack]
    change entry.regs.get .rsp - 152#64 - 8#64 + 8#64 + 104#64 + 48#64 = _
    bv_omega
  rw [eq,byteView_read64,d.link p,← byteView_read64]
  exact p.challenge.validation.setup.rights.target

#print axioms ToSeed.bound
#print axioms ToReturn.link
#print axioms ToReturn.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
