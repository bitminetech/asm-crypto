import Proofs.KzgVerifyBlobKzgProofBatch.X86PointSites

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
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

open Tail (Passed Step)
open Differences (Progress)
variable {row : Values} {m : Cpu} {tr : BodyTrace} {trace : Trace}

theorem Body.passed (run : Body ctx v (l.scratch v) i s tr t)
    (d : Tail.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (before : Differences.Current v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i row) :
    Passed ctx l v caller s t ∧ t.rip = PointAdd.link ctx false ∧ t.ms = none := by
  cases run with
  | mk first gen moved mul add =>
    have h := first.passed d valid space held before
    have d₁ := d.advance h.1.toStep space
    have n := gen.passed moved d₁ valid space held
    have d₂ := d₁.advance n.1.toStep space
    have k := mul.passed d₂ valid space held
    have j := add.passed (d₂.advance k.1.toStep space) valid space held (fun _ => before.lt)
    exact ⟨((h.1.trans n.1).trans k.1).trans j.1,add.pc,j.2⟩

structure BodyAccess (ctx : Context) (l : Caller.Layout) (v : Input) (i : Nat) (s : Cpu) : Prop where
  prep : Delta.Plan ctx s
  copy : ∀ {log₁ t}, Delta.Prepare ctx (l.scratch v) v.blobs.size i s log₁ t → Transport.GeneratorAccess ctx (l.scratch v) t
  mul : ∀ {log₁ t m}, Delta.Prepare ctx (l.scratch v) v.blobs.size i s log₁ t →
    ∀ gen : Transport.GenSetup ctx (l.scratch v) t, Moved gen m → PointFront.MultiplyAt ctx m
  add : ∀ {log₁ t m log₂ u}, Delta.Prepare ctx (l.scratch v) v.blobs.size i s log₁ t →
    ∀ gen : Transport.GenSetup ctx (l.scratch v) t, Moved gen m →
    PointFront.MulRun ctx (l.scratch v) v.blobs.size i m log₂ u → PointFront.AddAt ctx false u

def BodyAccess.setup (g : BodyAccess ctx l v i s)
    (d : Tail.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (before : Differences.Current v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i row)
    (idx : Loops.index s = BitVec.ofNat 64 i)
    (prep : Delta.Setup ctx (l.scratch v) v.blobs.size i s) :
    Setup ctx v (l.scratch v) i s := by
  let copy := fun {log₁ t} (first : Delta.Prepare ctx (l.scratch v) v.blobs.size i s log₁ t) => show Transport.GenSetup ctx (l.scratch v) t from by
    have h := first.passed d valid space held before
    exact (g.copy first).setup (d.advance h.1.toStep space) (first.result valid.ready before).1 h.2
  refine ⟨prep,copy,?_,?_⟩
  · intro log₁ t m first moved
    let gen := copy first
    have h := first.passed d valid space held before
    have d₁ := d.advance h.1.toStep space
    have n := gen.passed moved d₁ valid space held
    have d₂ := d₁.advance n.1.toStep space
    exact (g.mul first gen moved).site d₂ space n.2.1 n.2.2
  · intro log₁ t m log₂ u first moved mul
    let gen := copy first
    have h := first.passed d valid space held before
    have d₁ := d.advance h.1.toStep space
    have n := gen.passed moved d₁ valid space held
    have d₂ := d₁.advance n.1.toStep space
    have k := mul.passed d₂ valid space held
    have index := k.1.index.trans (n.1.index.trans (h.1.index.trans idx))
    exact (g.add first gen moved mul).site (d₂.advance k.1.toStep space) space index mul.pc k.2

#print axioms Body.passed
#print axioms BodyAccess.setup
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
