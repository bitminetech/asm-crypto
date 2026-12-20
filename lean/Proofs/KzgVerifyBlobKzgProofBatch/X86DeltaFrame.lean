import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaReturn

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

theorem Canon.passed (h : Canon ctx (l.scratch v) v.blobs.size i s) (d : Tail.Current l v caller s)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (ready : Ready (l.scratch v) cap v.blobs.size)
    (walk : Serial (h.site.child ready) e t) :
    Passed ctx l v caller s t ∧ t.ms = none := by
  have kept : Held h.cpu t := canonicalHeld _ walk
  refine ⟨?_,walk.kept.live⟩
  apply (h.registers.trans kept).passed d (h.restored walk.kept.stack) _ space held
  apply (h.effect d space).trans
  have ok := ready.usable 524320 32 (by decide) (by have := ready.space;omega)
  have outside : ∀ q, ¬(Crypto.Kzg.FrCanonical.X86_64.ownedStack h.cpu).Contains q → ¬(outputRegion h.cpu).Contains q →
      (Crypto.X86_64.byteView t.mem).cells q = (Crypto.X86_64.byteView h.cpu.mem).cells q := walk.outside
  rw [h.site.dst] at outside
  apply space.slot (depth := 136) (by change 136 ≤ 3688;decide) ok
  intro q stack _ miss
  apply outside q _ miss
  change ¬(⟨h.cpu.regs.get .rsp - 136#64,136⟩ : Region).Contains q
  rw [h.stack d]
  exact stack

theorem Prepare.passed (h : Prepare ctx (l.scratch v) v.blobs.size i s trace t)
    (d : Tail.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (before : Differences.Current v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i row) :
    Passed ctx l v caller s t ∧ t.ms = none := by
  cases h with
  | mk setup ready negRun limit run =>
    have first : Passed ctx l v caller s setup.mid := by
      rw [setup.returned]
      exact (setup.first.passed d valid space held before).1
    have last := setup.second.passed (d.advance first.toStep space) space held ready run
    exact ⟨first.trans last.1,last.2⟩

#print axioms Canon.passed
#print axioms Prepare.passed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
