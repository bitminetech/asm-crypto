import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearNext

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Weighting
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
variable {p : Bool} {trace : Trace} {rom : Rom}

structure AccessPlan (ctx : Context) (rom : Rom) (l : Caller.Layout) (v : Input) (a : Batch) (s : Cpu) where
  seed : Seed.AccessPlan ctx l v s
  first : ∀ {h i}, Seed.Run ctx v (l.scratch v) a s h i → LinearStage.AccessPlan ctx rom false l v a i
  products : ∀ {h i b j}, Seed.Run ctx v (l.scratch v) a s h i →
    LinearStage.Advance ctx rom false v (l.scratch v) a i b j → WeightStage.AccessPlan ctx l v true 0 j
  second : ∀ {h i b j c k}, Seed.Run ctx v (l.scratch v) a s h i →
    LinearStage.Advance ctx rom false v (l.scratch v) a i b j →
    WeightStage.Complete ctx v (l.scratch v) true a 0 j c k → LinearStage.AccessPlan ctx rom true l v a k

variable {q : Seed.Trace} {b : LinearStage.Segment} {c : WeightStage.Trace}

theorem beforeProducts (seed : Seed.Run ctx v (l.scratch v) a s q t)
    (first : LinearStage.Advance ctx rom false v (l.scratch v) a t b u)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Movement ctx l v caller s u ∧ WeightStage.Position ctx l v caller true 0 u ∧
    Weights.Invariant true v (l.scratch v) (Crypto.X86_64.byteView u.mem) a 0 := by
  have init := (seed.result valid.ready).1
  have m := seed.movement d valid space held
  have now := d.advance m space held
  exact ⟨m.trans (first.movement now valid space held),first.products now valid space held init,
    (first.result valid.ready init).1⟩

theorem beforeSecond (seed : Seed.Run ctx v (l.scratch v) a s q t)
    (first : LinearStage.Advance ctx rom false v (l.scratch v) a t b u)
    (products : WeightStage.Complete ctx v (l.scratch v) true a 0 u c f)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Movement ctx l v caller s f := by
  obtain ⟨m,pos,_⟩ := beforeProducts seed first d valid space held
  exact m.trans (products.run.movement pos.toCurrent space held valid)

def AccessPlan.support (plan : AccessPlan ctx rom l v a s)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (pc : s.rip = ctx.base + 704#64) (live : s.ms = none)
    (random : Transcript.Randomized v (l.scratch v) (Crypto.X86_64.byteView s.mem) a) :
    Support ctx rom v (l.scratch v) a s := by
  refine ⟨plan.seed.support d valid space held pc live random,?_,?_,?_⟩
  · intro q t seed
    have cur := d.advance (seed.movement d valid space held) space held
    exact (plan.first seed).setup cur valid space held (seed.result valid.ready).2.1 seed.live
  · intro q t b u seed first
    obtain ⟨_,pos,values⟩ := beforeProducts seed first d valid space held
    exact (plan.products seed first).support pos space held valid values
  · intro q t b u c f seed first products
    have cur := d.advance (beforeSecond seed first products d valid space held) space held
    exact (plan.second seed first products).setup cur valid space held products.pc products.run.live

#print axioms beforeProducts
#print axioms beforeSecond
#print axioms AccessPlan.support
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Weighting
