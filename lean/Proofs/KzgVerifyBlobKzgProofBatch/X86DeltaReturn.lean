import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaRegisters

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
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

open Tail (Held Passed)
open Differences (neg scalar)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.X86_64 (wideStack outputRegion)
open Crypto.Kzg.G1Fft.X86_64.Session.Canonical (Serial)
variable {row : Values} {cap : Nat} {trace : PrepTrace}

open Crypto.Kzg.FrCanonical.X86_64 (Invocation)

theorem canonicalHeld {base : Address} (c : Invocation base)
    (walk : Serial c e t) : Held c.cpu t := by
  have k := walk.kept
  exact ⟨⟨k.vals,k.count,k.roots,k.depth,k.stride,k.index⟩⟩

theorem Front.restored (h : Front ctx (l.scratch v) v.blobs.size i p s) (ret : t.regs.get .rsp = h.cpu.regs.get .rsp + 8#64) :
    t.regs.get .rsp = s.regs.get .rsp := by
  have eq : h.cpu.regs.get .rsp = s.regs.get .rsp - 8#64 := h.enter.2.2.2.2.2.1
  rw [ret,eq];bv_omega

theorem Negative.passed (h : Negative ctx (l.scratch v) v.blobs.size i s)
    (d : Tail.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (before : Differences.Current v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i row) :
    Passed ctx l v caller s (Negate.out h.cpu) ∧ (Negate.out h.cpu).ms = none := by
  let c := h.site.child valid.ready (h.current valid.ready before)
  have eq : c.cpu = h.cpu := rfl
  have eff := Crypto.Kzg.VerifyImpl.X86_64.Neg.completed c
  rw [eq] at eff
  obtain ⟨m,_,sp,live,regs⟩ := eff
  have kept : Held h.cpu (Negate.out h.cpu) :=
    ⟨⟨regs .rbx (by decide) (by decide),
      regs .rbp (by decide) (by decide),
      regs .r12 (by decide) (by decide),
      regs .r14 (by decide) (by decide),
      regs .r15 (by decide) (by decide),
      regs .r13 (by decide) (by decide)⟩⟩
  have ok := valid.ready.usable 524784 32 (by decide) (by have := valid.ready.space;omega)
  refine ⟨?_,live⟩
  apply (h.registers.trans kept).passed d (h.restored sp) _ space held
  apply (h.effect d space).trans
  apply space.slot (Nat.zero_le _) ok
  intro q _ _ miss
  apply m.frame q
  rw [h.site.dst]
  exact miss

#print axioms canonicalHeld
#print axioms Front.restored
#print axioms Negative.passed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
