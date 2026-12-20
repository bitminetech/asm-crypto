import Proofs.KzgVerifyBlobKzgProofBatch.X86CountSaved

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Tail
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

structure Packet (l : Caller.Layout) (v : Input) (caller s : Cpu) : Prop extends Base l v caller s where
  packet : s.regs.get .r12 = pairs (l.scratch v)

theorem Packet.keep (d : Packet l v caller s) (h : Held s t) (stack : t.regs.get .rsp = s.regs.get .rsp) :
    Packet l v caller t :=
  ⟨⟨stack.trans d.stack,h.cfg.trans d.cfg,h.scratch.trans d.scratch,h.out.trans d.out⟩,
    h.keys.trans d.packet⟩

#print axioms Packet.keep
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Tail

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketCount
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

theorem Setup.afterCount (h : Setup ctx (l.scratch v) s) (d : Tail.Base l v caller s) :
    Tail.Packet l v caller h.mid := by
  rw [h.actual]
  obtain ⟨_,stack,dst,work,_⟩ := h.first.state
  obtain ⟨cfg,out,_⟩ := saved s h.first.live
  exact ⟨⟨stack.trans d.stack,cfg.trans d.cfg,work,out.trans d.out⟩,dst⟩

theorem Setup.effect (h : Setup ctx (l.scratch v) s)
    (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller)) :
    Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView h.copy.out.mem) := by
  obtain ⟨_,src,dst,stored⟩ := h.state
  have room := valid.ready.space
  have ok := valid.ready.usable 524928 8 (by decide) (by omega)
  have first : Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView h.mid.mem) := by
    rw [stored]
    apply space.slot (Nat.zero_le _) ok
    exact fun q _ _ => BlsPairingCheck.outside_store (a := pairs (l.scratch v)) (Crypto.X86_64.byteView s.mem) 2#64 ok.valid q
  apply first.trans
  have copied := h.copy.result.2.2.1
  have len : (Transport.chunk .proofs).words = 18 := rfl
  rw [dst,src,addr _ 8 144,len] at copied
  rw [show 524928 + 8 = (524936 : Nat) from rfl] at copied
  rw [copied]
  have next := valid.ready.usable 524936 144 (by decide) (by omega)
  apply space.slot (Nat.zero_le _) next
  intro q _ _ miss
  have keep := BlsFp12Conjugate.copied_outside (Crypto.X86_64.byteView h.mid.mem) (slot (l.scratch v) 524936 144).base
    (slot (l.scratch v) 524352 144).base 18 next.valid q miss
  exact keep

theorem Setup.frameState (h : Setup ctx (l.scratch v) s)
    (moved : PacketBuild.CopiedTo h t) (d : Tail.Base l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) :
    Tail.Packet l v caller t ∧ Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) ∧ t.ms = none := by
  cases moved
  exact ⟨(h.afterCount d).keep h.copy.held h.copy.result.2.1,h.effect valid space,h.copy.live⟩

#print axioms Setup.afterCount
#print axioms Setup.effect
#print axioms Setup.frameState
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketCount
