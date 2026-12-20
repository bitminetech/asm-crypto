import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferGrants

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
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

open Crypto.Kzg.VerifyImpl.ARM64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Tail (Held Passed)
open Differences (tmp Generator)
open Crypto.BlsSkToPk (Literals install)
variable {c : Piece}

attribute [local irreducible] block selected

structure GeneratorAccess (ctx : Context) (r : Region) (s : State) : Prop where
  xy : Access ctx .generator s
  one : ∀ h : Site ctx .generator s, Access ctx .one h.out
  fixed : ∀ h : Site ctx .generator s, Literals s.mem (origin ctx.base s .generator) (origin ctx.base h.out .one)
  valid : ∀ h : Site ctx .generator s, (⟨origin ctx.base h.out .one,48⟩ : Region).Valid
  apart : ∀ h : Site ctx .generator s, (tmp r).Disjoint ⟨(origin ctx.base h.out .one),48⟩

def GeneratorAccess.setup (g : GeneratorAccess ctx (l.scratch v) s)
    (d : Tail.Current l v caller s) (pos : s.pc = Canonical.link ctx) (live : s.status = .Running) :
    GenSetup ctx (l.scratch v) s := by
  let h := g.xy.site pos live
  have ptr : s.readReg64 .x28 = (l.scratch v).base + 524328#64 := d.ptr
  exact ⟨h,ptr,h.out,rfl,(g.one h).site h.result.1 h.live,h.held.ptr.trans ptr,
    g.fixed h,g.valid h,g.apart h⟩

theorem GenSetup.held (h : GenSetup ctx (l.scratch v) s) : Held s h.one.out := by
  have a : Held s h.middle := by rw [h.moved];exact h.xy.held
  exact a.trans h.one.held

theorem GenSetup.passed (h : GenSetup ctx (l.scratch v) s) (eq : DifferenceStage.Moved h t)
    (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Passed ctx l v caller s t ∧ t.pc = ctx.base + BitVec.ofNat 64 (stop .one) ∧ t.status = .Running := by
  cases eq
  have ready := valid.ready
  obtain ⟨pos,sp,out,_⟩ := h.result ready
  refine ⟨h.held.passed sp ?_ space held,pos,h.one.live⟩
  have slot := ready.usable 524784 144 (by decide) (by have := ready.space;omega)
  exact space.slot (Nat.zero_le _) slot (fun q _ _ => out.keep q)

#print axioms GeneratorAccess.setup
#print axioms GenSetup.held
#print axioms GenSetup.passed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
