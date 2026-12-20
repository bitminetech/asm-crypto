import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearMemory
import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearStable

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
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
variable {p : Bool} {trace : Trace} {seg : Segment} {j : Linear} {rom : Rom}

open Weights (phase)

theorem Run.movement (h : Run ctx rom j (l.scratch v) v.blobs.size a s trace u)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Movement ctx l v caller s u := by
  have regs := h.stable
  exact ⟨⟨regs.cfg,
    regs.blobs,
    regs.keys,
    regs.scratch,
    regs.out,
    regs.count⟩,
    (h.result valid.ready).2.2.2.1,
    ((h.effect d space valid).scheduled ctx.parent).progress space held
      (Initialize.split space.room) (by change 80 ≤ 152;decide)⟩

structure ResetAccess (ctx : Context) (p : Bool) (s : Cpu) : Prop extends Records.Installed ctx s where
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s (reset p)

structure AccessPlan (ctx : Context) (rom : Rom) (p : Bool) (l : Caller.Layout) (v : Input)
    (a : Batch) (s : Cpu) where
  access : StartAccess ctx rom (phase p) l v s
  resume : ∀ {trace u}, Run ctx rom (phase p) (l.scratch v) v.blobs.size a s trace u →
    ResetAccess ctx p u

def AccessPlan.setup (plan : AccessPlan ctx rom p l v a s)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (pos : s.rip = ctx.base + BitVec.ofNat 64 (offset (phase p))) (live : s.ms = none) :
    Setup ctx rom p v (l.scratch v) a s := by
  refine ⟨plan.access.site d space pos live,?_⟩
  intro trace u run
  have g := plan.resume run
  have c := d.advance (run.movement d valid space held) space held
  have here := c.slot space 80 (by decide)
  exact ⟨g.profile,g.code,g.entry,run.live,g.ready,here.1,here.2⟩

#print axioms Run.movement
#print axioms AccessPlan.setup
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
