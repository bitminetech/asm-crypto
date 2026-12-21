import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketAddFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPoints
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

structure AccessPlan (ctx : Context) (l : Caller.Layout) (v : Input) (s : CPU) : Prop where
  front : PacketFront.Access ctx .flip s
  flip : Flip.Accesses ctx (l.scratch v) l.settings (PacketFront.entry ctx .flip s)
  add : ∀ {e t}, Flip.Enter ctx v (l.scratch v) l.settings l.valid s e t → PointFront.AddAt ctx true t

def AccessPlan.setup (g : AccessPlan ctx l v s)
    (d : Tail.Packet l v caller s) (space : Caller.Space l v (frame caller))
    (data : Caller.Contents l v s.mem)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (Transport.stop .proofs)) :
    Setup ctx v (l.scratch v) l.settings l.valid s := by
  let h := g.front.front d pos
  have settings := ((h.effect).inputs space data).settings
  refine ⟨⟨h,g.flip,settings⟩,?_⟩
  intro e t flip
  obtain ⟨now,_,next⟩ := flip.frameState d space
  exact (g.add flip).packet now space next

theorem Run.frameState {tr : Trace} (h : Run ctx v (l.scratch v) l.settings l.valid s tr t)
    (d : Tail.Packet l v caller s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller)) :
    Tail.Packet l v caller t ∧ Caller.Effect l v (frame caller) s.mem t.mem ∧
    t.pc = PointAdd.link ctx true := by
  cases h with
  | mk flip add =>
    obtain ⟨now,eff,_⟩ := flip.frameState d space
    obtain ⟨last,after,exit⟩ := add.packet now valid space
    exact ⟨last,eff.trans after,exit⟩

#print axioms AccessPlan.setup
#print axioms Run.frameState
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPoints
