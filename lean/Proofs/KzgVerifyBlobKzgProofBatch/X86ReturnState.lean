import Proofs.KzgVerifyBlobKzgProofBatch.X86ReturnGrant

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

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

structure Complete (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : Cpu)
    (trace : Journey.Trace) (u : Cpu) : Prop where
  run : Journey.Run parent ctx rom v (l.buffers v) l.settings l.valid time entry trace u
  bound : trace.steps ≤ Journey.limit parent ctx (l.buffers v) v.blobs.size
  answer : Interior.Answer v l.valid u
  restore : Epilogue.Restores entry u
  inputs : Caller.Contents l v (Crypto.X86_64.byteView u.mem)
  rollback : (reference v).2 = none → Unchanged (Crypto.X86_64.byteView entry.mem) (Crypto.X86_64.byteView u.mem) l.out
  boundary : Caller.Boundary parent l v (frame entry) (Crypto.X86_64.byteView entry.mem) (Crypto.X86_64.byteView u.mem)

theorem Stopped.complete {xs} (h : Stopped parent ctx rom l v time entry xs u) :
    Complete parent ctx rom l v time entry xs u :=
  ⟨h.run,h.bound,h.answer,h.restore,h.inputs,(fun _ => h.output),h.boundary⟩

theorem ToReturn.complete (d : ToReturn parent ctx rom l v time entry e log a u tr z) (p : DecisionPlan parent ctx rom l v time entry)
    (ptr : ctx.stack = (frame entry).child) (exit : Success.Start (records ctx parent) z) :
    Complete parent ctx rom l v time entry (.full e (.checked (.checked log tr) (Success.log z))) (Success.cpu z) := by
  have ret := exit.result
  have setup := p.challenge.validation.setup
  have space := setup.space
  have held := p.challenge.held
  have post : Caller.Published parent l v (frame entry) 48 (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory entry 6)) (Crypto.X86_64.byteView (Success.cpu z).mem) := by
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
      (post.returnWord space.room held rfl p.challenge.validation.slot)
  · exact post.inputs space held (Initialize.saveInputs space setup.inputs)
  · simp [ref]
  · have bounds := Initialize.split space.room
    exact .finish space d.seed.valid.ready.enough post.header post.frame
      (fun q off => (Initialize.saved (s := entry)).outside bounds.savedValid q (mt (bounds.savedIn q) off))

#print axioms Stopped.complete
#print axioms ToReturn.complete
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
