import Proofs.KzgVerifyBlobKzgProofBatch.X86FlipFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

open PointSetup (Kind)
variable {kind : Kind} {tr : Trace}

theorem Front.packetStack (h : Front ctx (l.scratch v) v.blobs.size 0 .packet s) (d : Tail.Packet l v caller s) :
    h.cpu.regs.get .rsp = (frame caller).child := by
  exact h.stack.trans (congrArg (· - 8#64) d.stack)

theorem Front.packetEffect (h : Front ctx (l.scratch v) v.blobs.size i kind s) (d : Tail.Packet l v caller s) (space : Caller.Space l v (frame caller)) :
    Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView h.cpu.mem) := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.2.1,byteView_write64,PointArgs.sp,d.stack]
  have same := fun q => BlsPairingCheck.outside_store (byteView s.mem)
    (Dispatch.link 5 (PointSetup.call kind) ctx.base) space.link q
  exact ⟨fun q hq => same q (fun bad => space.linkScratch q ⟨bad,space.valid.header_in q hq⟩),
    fun q _ away _ => same q away⟩

def AddAt.packet (g : AddAt ctx true s)
    (d : Tail.Packet l v caller s) (space : Caller.Space l v (frame caller))
    (pos : s.rip = Flip.link ctx) (live : s.ms = none) :
    SumSetup ctx (l.scratch v) v.blobs.size 0 true s := by
  let h : Front ctx (l.scratch v) v.blobs.size 0 .packet s := by
    have b := g.args
    refine ⟨⟨(by simp),(by simp),(by simp),
      d.scratch,fun _ => d.packet,b.profile,pos,b.code,b.entry,live,b.ready,b.can,b.push,?_,?_⟩,_,rfl⟩
    · rw [PointArgs.sp,d.stack];exact space.link
    · rw [PointArgs.sp,d.stack];exact space.linkScratch
  exact ⟨h,g.callee.available (h.packetStack d) space⟩

theorem SumRun.packet (run : SumRun ctx (l.scratch v) v.blobs.size 0 true s tr t)
    (d : Tail.Packet l v caller s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller)) :
    Tail.Packet l v caller t ∧ Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) ∧
    t.rip = PointAdd.link ctx true ∧ t.ms = none := by
  cases run with
  | mk h path effect bound =>
    have regs := h.registers.trans (savedHeld effect.saved)
    refine ⟨d.keep regs (h.restored effect.sp),?_,effect.pc,effect.live⟩
    apply (h.packetEffect d space).trans
    have ok := valid.ready.usable 525368 144 (by decide) (by have := valid.ready.space;omega)
    apply space.slot (depth := 1384) (by change 1384 ≤ 3688;decide) ok
    intro q stack _ miss
    apply effect.outside q _ miss
    rw [h.packetStack d]
    exact stack

#print axioms Front.packetStack
#print axioms Front.packetEffect
#print axioms AddAt.packet
#print axioms SumRun.packet
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
