import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReturnGrant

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


structure Complete (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : CPU)
    (trace : Journey.Trace) (u : CPU) : Prop where
  run : Journey.Run parent ctx rom v (l.buffers v) l.settings l.valid time entry trace u
  bound : trace.steps ≤ Journey.limit parent ctx (l.buffers v) v.blobs.size
  answer : Interior.Answer v l.valid u
  restore : Epilogue.Restores entry u
  inputs : Caller.Contents l v u.mem
  rollback : (reference v).2 = none → Unchanged entry.mem u.mem l.out
  boundary : Caller.Boundary parent l v (frame entry) entry.mem u.mem

theorem Stopped.complete {xs} (h : Stopped parent ctx rom l v time entry xs u) :
    Complete parent ctx rom l v time entry xs u :=
  ⟨h.run,h.bound,h.answer,h.restore,h.inputs,(fun _ => h.output),h.boundary⟩

theorem ToReturn.complete (d : ToReturn parent ctx rom l v time entry e log a u tr z) (p : DecisionPlan parent ticks ctx rom l v time entry)
    (ptr : ctx.stack = (frame entry).child) (exit : Success.Start (records ctx parent) z) :
    Complete parent ctx rom l v time entry (.full e (.checked (.checked log tr) (Success.log z))) (Success.cpu z) := by
  have ret := exit.result
  have setup := p.challenge.validation.setup
  have space := setup.space
  have held := p.challenge.held
  have post : Caller.Published parent l v (frame entry) 112 (Crypto.Kzg.BatchImages.RISCV64.stackMemory entry) (Success.cpu z).mem := by
    rw [ret.mem]
    exact d.published
  obtain ⟨_,_,cost,b,ref,answer⟩ := d.run.result d.seed.valid.ready
  refine ⟨.full d.seed.route (.checked (.checked d.seed.run d.seed.result d.run) exit),
    Nat.add_le_add d.seed.route.2.1 (Nat.add_le_add
      (Nat.add_le_add (d.seed.bound space ptr) cost) (Interior.exitSize z).le),?_,?_,?_,?_,?_⟩
  · unfold Interior.Answer
    rw [ref,ret.mem]
    refine ⟨ret.status,?_⟩
    intro y ok
    cases Option.some.inj ok
    exact answer
  · exact (ret.reloaded d.stack).restore space post.saved
  · exact post.inputs space held (Initialize.saveInputs space setup.inputs)
  · simp [ref]
  · have bounds := Initialize.split space.room
    exact .finish space d.seed.valid.ready.enough post.header post.frame
      (fun q off => (Initialize.saved (s := entry)).outside bounds.savedValid q (mt (bounds.savedIn q) off))

#print axioms Stopped.complete
#print axioms ToReturn.complete
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
