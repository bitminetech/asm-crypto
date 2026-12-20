import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPairGrant

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Differences (pairs NativePacket Sums)
open Crypto.BlsPairingCheck.RISCV64 (buffers Begin Inputs SamePublic Outcome instructionBound)
open Crypto.Kzg.BatchImages.Workspace (slot)


structure Trace where
  args : Events
  body : Crypto.BlsPairingCheck.RISCV64.Trace

def Trace.steps (tr : Trace) := tr.args.length + tr.body.length

inductive Run (ctx : Context) (r : Region) (cfg out : Address) (s : CPU) :
    Trace → CPU → Prop where
  | mk {e u} (h : Setup ctx r cfg out s) (path : Crypto.BlsPairingCheck.RISCV64.Path h.cpu ctx.parent h.cpu e u)
      (effect : Outcome h.cpu u (packet (pairs r) s.mem))
      (bound : e.length ≤ instructionBound 2) :
    Run ctx r cfg out s ⟨PacketFront.headLog ctx .check s,e⟩ u

variable {ctx : Context} {v : Input} {r : Region} {cfg out : Address}
    {s t u : CPU} {a : Batch} {tr : Trace}

theorem Run.result (h : Run ctx r cfg out s tr u) (ready : Ready r v.capacity v.blobs.size)
    (before : NativePacket (pairs r) s.mem v.setup a) :
    u.pc = PacketFront.link ctx .check ∧ u.reg 2 = s.reg 2 + 48#64 ∧
    u.mem.read64 out = (if Projective.nativeVerdict v.setup a then 1 else 0) ∧
    tr.steps ≤ 8 + instructionBound 2 := by
  cases h with
  | mk setup path effect bound =>
    have value := effect.value
    rw [setup.buffers_eq ready before,before.verdict_eq] at value
    refine ⟨effect.link.trans setup.enter.2.2.1,?_,value,
      Nat.add_le_add (PacketFront.length ctx .check s) bound⟩
    exact effect.stack.trans setup.stack

theorem Setup.pair (h : Setup ctx r cfg out s) (g : Setup ctx r cfg out t)
    (ready : Ready r v.capacity v.blobs.size) (stack : s.reg 2 = t.reg 2)
    (left : NativePacket (pairs r) s.mem v.setup a)
    (right : NativePacket (pairs r) t.mem v.setup a) :
    ∃ tr u z, Run ctx r cfg out s tr u ∧ Run ctx r cfg out t tr z := by
  obtain ⟨args,sp⟩ := h.toFront.pair g.toFront stack
  have pub : SamePublic h.cpu g.cpu :=
    ⟨h.enter.2.1.trans g.enter.2.1.symm,sp,h.enter.2.2.1.trans g.enter.2.2.1.symm,
     (h.buffers_eq ready left).trans (g.buffers_eq ready right).symm⟩
  have other := g.inputs ready right
  rw [← left.same right] at other
  obtain ⟨u,z,e,bound,l,k,first,second⟩ := Crypto.BlsPairingCheck.RISCV64.serial
    (h.begin ready left) (g.begin ready right) pub (h.inputs ready left) other
  rw [h.buffers_eq ready left] at bound
  rw [left.same right] at second
  refine ⟨_,u,z,.mk h l first bound,?_⟩
  rw [args]
  exact .mk g k second bound

#print axioms Run.result
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing
