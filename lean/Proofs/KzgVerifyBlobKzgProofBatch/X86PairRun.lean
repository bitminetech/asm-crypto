import Proofs.KzgVerifyBlobKzgProofBatch.X86PairGrant

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Pairing
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)



open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Differences (pairs NativePacket Sums)
open Crypto.BlsPairingCheck.X86_64 (buffers Begin Inputs SamePublic Outcome instructionBound)
open Crypto.Kzg.BatchImages.Workspace (slot)

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

structure Trace where
  args : Events
  body : Events

def Trace.steps (tr : Trace) := tr.args.length + tr.body.length

inductive Run (ctx : Context) (r : Region) (cfg out : Address) (s : Cpu) :
    Trace → Cpu → Prop where
  | mk {e u} (h : Setup ctx r cfg out s) (path : Crypto.BlsPairingCheck.X86_64.Path h.cpu ctx.auth h.cpu e u)
      (effect : Outcome h.cpu u (packet (pairs r) (byteView s.mem)))
      (bound : e.length ≤ instructionBound 2) :
    Run ctx r cfg out s ⟨PacketFront.headLog ctx .check s,e⟩ u

variable {ctx : Context} {v : Input} {r : Region} {cfg out : Address}
    {s t u : Cpu} {a : Batch} {tr : Trace}

theorem Run.result (h : Run ctx r cfg out s tr u) (ready : Ready r v.capacity v.blobs.size)
    (before : NativePacket (pairs r) (byteView s.mem) v.setup a) :
    u.rip = PacketFront.link ctx .check ∧ PointArgs.sp u = PointArgs.sp s ∧
    (byteView u.mem).read64 out = (if Projective.nativeVerdict v.setup a then 1 else 0) ∧
    tr.steps ≤ 8 + instructionBound 2 := by
  cases h with
  | mk setup path effect bound =>
    have value := effect.value
    rw [setup.buffers_eq ready before,before.verdict_eq] at value
    refine ⟨effect.link.trans setup.enter.2.2.1,?_,value,
      Nat.add_le_add (PacketFront.length ctx .check s) bound⟩
    have eq : PointArgs.sp u = PointArgs.sp setup.cpu + 8#64 := effect.stack
    rw [eq,setup.stack,BitVec.sub_add_cancel]

theorem Setup.pair (h : Setup ctx r cfg out s) (g : Setup ctx r cfg out t)
    (ready : Ready r v.capacity v.blobs.size) (stack : PointArgs.sp s = PointArgs.sp t)
    (left : NativePacket (pairs r) (byteView s.mem) v.setup a)
    (right : NativePacket (pairs r) (byteView t.mem) v.setup a) :
    ∃ tr u z, Run ctx r cfg out s tr u ∧ Run ctx r cfg out t tr z := by
  obtain ⟨args,sp⟩ := h.toFront.pair g.toFront stack
  have pub : SamePublic h.cpu g.cpu :=
    ⟨h.enter.2.1.trans g.enter.2.1.symm,sp,h.enter.2.2.1.trans g.enter.2.2.1.symm,
     (h.buffers_eq ready left).trans (g.buffers_eq ready right).symm⟩
  have other := g.inputs ready right
  rw [← left.same right] at other
  obtain ⟨u,z,e,bound,l,k,first,second⟩ := Crypto.BlsPairingCheck.X86_64.serial
    (h.begin ready left) (g.begin ready right) pub (h.inputs ready left) other
  rw [h.buffers_eq ready left] at bound
  rw [left.same right] at second
  refine ⟨_,u,z,.mk h l first bound,?_⟩
  rw [args]
  exact .mk g k second bound

#print axioms Run.result
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Pairing
