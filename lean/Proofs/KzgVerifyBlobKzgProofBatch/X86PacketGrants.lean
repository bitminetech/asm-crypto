import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketSaved

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketFront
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

open PacketSetup (Kind)
variable {kind : Kind}

structure Access (ctx : Context) (kind : Kind) (s : Cpu) : Prop extends Records.Installed ctx s where
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s (PacketSetup.ops kind)
  can : canonical (target ctx kind) = true
  push : Crypto.HMACSHA256.X86_64.PermittedAccesses ctx.auth
    (Crypto.ChaCha20.X86_64.execute (PacketSetup.ops kind) s)
    (Calls.call ctx.profile (PacketSetup.call ctx.adx kind)) (Calls.callPush s)

def Access.front (g : Access ctx kind s)
    (d : Tail.Packet l v caller s) (space : Caller.Space l v (frame caller))
    (pos : s.rip = ctx.base + BitVec.ofNat 64 (PacketSetup.offset kind)) (live : s.ms = none) :
    Front ctx (l.scratch v) l.settings l.valid kind s := by
  refine ⟨⟨fun _ => d.cfg,d.packet,fun _ => d.scratch,fun _ => d.out,
    g.profile,pos,g.code,g.entry,live,g.ready,g.can,g.push,?_,?_⟩,_,rfl⟩
  · rw [PointArgs.sp,d.stack];exact space.link
  · rw [PointArgs.sp,d.stack];exact space.linkScratch

theorem Front.registers (h : Front ctx (l.scratch v) l.settings l.valid kind s) : Tail.Held s h.cpu := by
  rw [h.actual]
  exact PacketSetup.held ctx.adx kind ctx.profile ctx.base s h.start.live

theorem Front.flipStack (h : Front ctx (l.scratch v) l.settings l.valid .flip s) (d : Tail.Packet l v caller s) :
    h.cpu.regs.get .rsp = (frame caller).child := by
  exact h.stack.trans (congrArg (· - 8#64) d.stack)

theorem Front.effect (h : Front ctx (l.scratch v) l.settings l.valid kind s) (d : Tail.Packet l v caller s) (space : Caller.Space l v (frame caller)) :
    Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView h.cpu.mem) := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.2.1,byteView_write64,PointArgs.sp,d.stack]
  have same := fun q => BlsPairingCheck.outside_store (byteView s.mem)
    (Dispatch.link 5 (PacketSetup.call ctx.adx kind) ctx.base) space.link q
  exact ⟨fun q hq => same q (fun bad => space.linkScratch q ⟨bad,space.valid.header_in q hq⟩),
    fun q _ away _ => same q away⟩

#print axioms Access.front
#print axioms Front.registers
#print axioms Front.flipStack
#print axioms Front.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketFront
