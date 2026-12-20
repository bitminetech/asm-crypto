import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaRegisters

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Tail (Held Passed)
open Differences (neg scalar)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.ARM64 (stackRegion outputRegion)
open Crypto.Kzg.G1Fft.ARM64.Session.Canonical (Serial)
variable {row : Values} {cap : Nat} {trace : PrepTrace}

open Crypto.Kzg.FrCanonical.ARM64 (Invocation call_ready return_frame serial_result)

theorem canonicalHeld {base : Address} (c : Invocation base)
    (walk : Serial c e t) : Held c.cpu t := by
  obtain ⟨_,_,_,path,_,last⟩ := walk.path
  rw [last]
  have ready := call_ready c
  obtain ⟨v,m,value,_,live,ok⟩ := ready.multiply
  have result := serial_result ready v m value live ok (return_frame ready v m)
  exact ⟨⟨congrFun result.abi.nonvolatile 1,
    congrFun result.abi.nonvolatile 2,
    congrFun result.abi.nonvolatile 3,
    congrFun result.abi.nonvolatile 4,
    congrFun result.abi.nonvolatile 5,
    congrFun result.abi.nonvolatile 6,
    congrFun result.abi.nonvolatile 7,
    congrFun result.abi.nonvolatile 8⟩,congrFun result.abi.nonvolatile 10⟩

theorem Front.restored (h : Front ctx (l.scratch v) v.blobs.size i p s) (ret : t.sp = h.cpu.sp) :
    t.sp = s.sp := by
  exact ret.trans h.enter.2.2.2.2.2.1

theorem Negative.passed (h : Negative ctx (l.scratch v) v.blobs.size i s)
    (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (before : Differences.Current v (l.scratch v) s.mem a i row) :
    Passed ctx l v caller s (Negate.out h.cpu) ∧ (Negate.out h.cpu).status = .Running := by
  let c := h.site.child valid.ready (h.current valid.ready before)
  have eq : c.cpu = h.cpu := rfl
  have eff := Crypto.Kzg.VerifyImpl.ARM64.Neg.completed c
  rw [eq] at eff
  obtain ⟨m,_,sp,live,regs⟩ := eff
  have kept : Held h.cpu (Negate.out h.cpu) :=
    ⟨⟨regs.regs 19#5 (by decide),
      regs.regs 20#5 (by decide),
      regs.regs 21#5 (by decide),
      regs.regs 22#5 (by decide),
      regs.regs 23#5 (by decide),
      regs.regs 24#5 (by decide),
      regs.regs 25#5 (by decide),
      regs.regs 26#5 (by decide)⟩,regs.regs 28#5 (by decide)⟩
  have ok := valid.ready.usable 524784 32 (by decide) (by have := valid.ready.space;omega)
  refine ⟨?_,live⟩
  apply (h.registers.trans kept).passed (h.restored sp) _ space held
  apply (h.effect).trans
  apply space.slot (Nat.zero_le _) ok
  intro q _ _ miss
  apply m.frame q
  rw [h.site.dst]
  exact miss

#print axioms canonicalHeld
#print axioms Front.restored
#print axioms Negative.passed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta
