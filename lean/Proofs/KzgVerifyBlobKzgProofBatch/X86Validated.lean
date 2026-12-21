import Proofs.KzgVerifyBlobKzgProofBatch.CallerBoundary
import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationAccess
import Proofs.KzgVerifyBlobKzgProofBatch.X86JourneyTrace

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
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]
variable {rom : Rom} {time : Nat} {e : Records.Events} {z : Cpu}

structure ToRows (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (l : Caller.Layout)
    (v : Input) (entry : Cpu) (e : Records.Events) (trace : Trace) (u : Cpu) : Prop where
  route : Route (records ctx parent) v entry e
  launch : Launch (records ctx parent) l v entry
  run : Run ctx v (l.buffers v) 0 (Initialize.first entry) trace u none
  stack : u.regs.get .rsp = ctx.stack + 8#64
  table : Tables l v u
  pc : u.rip = ctx.base + BitVec.ofNat 64 (x86Site .validate).stop
  batch : ∃ a, Rows v (l.scratch v) (Crypto.X86_64.byteView u.mem) v.blobs.size a ∧
    Aligned v.blobs.size a ∧ reference v = (0,some (verdict v.setup a))
  held : Caller.Unpublished l v (frame entry) 48 (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory entry 6)) (Crypto.X86_64.byteView u.mem)
  inputs : Caller.Contents l v (Crypto.X86_64.byteView u.mem)
  output : Unchanged (Crypto.X86_64.byteView entry.mem) (Crypto.X86_64.byteView u.mem) l.out

omit [Crypto.BlsG2Double.X86_64.FeatureProfile] in
theorem AccessPlan.validated (p : AccessPlan parent ctx l v entry)
    (start : Launch (Initial.records ctx parent) l v entry) (columns : Columns l v (Initialize.first entry))
    (ptr : ctx.stack = (frame entry).child) (path : Route (records ctx parent) v entry e)
    (run : Run ctx v (l.buffers v) 0 (Initialize.first entry) trace u none) :
    ToRows parent ctx l v entry e trace u := by
  obtain ⟨pc,batch⟩ := run.from_start start.valid
  obtain ⟨held,inputs,out⟩ := run.caller p.setup start ptr
  have support := p.validation start columns ptr
  exact ⟨path,start,run,support.exit_stack .first run rfl,
    run.tables .first p.setup start columns ptr rfl,pc,batch,held,inputs,out⟩

structure Stopped (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : Cpu)
    (log : Journey.Trace) (u : Cpu) : Prop where
  run : Journey.Run parent ctx rom v (l.buffers v) l.settings l.valid time entry log u
  bound : log.steps ≤ Journey.limit parent ctx (l.buffers v) v.blobs.size
  result : reference v = (u.regs.get .rax,none)
  restore : Epilogue.Restores entry u
  inputs : Caller.Contents l v (Crypto.X86_64.byteView u.mem)
  output : Unchanged (Crypto.X86_64.byteView entry.mem) (Crypto.X86_64.byteView u.mem) l.out
  boundary : Caller.Boundary parent l v (frame entry) (Crypto.X86_64.byteView entry.mem) (Crypto.X86_64.byteView u.mem)

theorem AccessPlan.short (p : AccessPlan parent ctx l v entry)
    (early : Early (records ctx parent) l v entry e u) :
    Stopped parent ctx rom l v time entry (.early e) u := by
  have bound := early.run.bound
  have before := early.restored
  have data : Caller.Contents l v (Crypto.X86_64.byteView u.mem) := by
    rw [before.mem]
    exact Initialize.saveInputs p.setup.space p.setup.inputs
  refine ⟨.early early.run,?_,?_,⟨before.stack,before.pc,before.regs⟩,data,early.out,
    .early p.setup.space.valid early.scratch early.outside⟩
  · exact Nat.le_trans (Nat.le_trans bound (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  · cases early.run.result with
    | rejected ref _ => exact Prod.ext ref.1.symm ref.2

theorem AccessPlan.badRow (p : AccessPlan parent ctx l v entry)
    (start : Launch (Initial.records ctx parent) l v entry) (ptr : ctx.stack = (frame entry).child)
    (path : Route (records ctx parent) v entry e)
    (run : Run ctx v (l.buffers v) 0 (Initialize.first entry) trace u (some check)) :
    Stopped parent ctx rom l v time entry (.full e (.rejected (.rejected (.rejected trace)))) u := by
  obtain ⟨ref,restore,inputs,out⟩ := run.rejected p.setup start ptr p.slot
  have effect := (run.caller p.setup start ptr).1
  have bounds := Initialize.split p.setup.space.room
  refine ⟨.full path (.rejected (.rejected (.rejected run (run.from_start start.valid)))),
    Nat.add_le_add path.2.1 ?_,ref,restore,inputs,out,
    .finish p.setup.space start.valid.ready.enough effect.header
      (fun q _ w k _ => effect.frame q w k)
      (fun q off => (Initialize.saved (s := entry)).outside bounds.savedValid q (mt (bounds.savedIn q) off))⟩
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans run.fromZero (Nat.le_add_right _ _))
    (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

#print axioms AccessPlan.validated
#print axioms AccessPlan.short
#print axioms AccessPlan.badRow
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
