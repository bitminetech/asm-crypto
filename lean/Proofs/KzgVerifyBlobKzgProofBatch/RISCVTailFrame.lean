import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightJourney

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

structure Held (s t : CPU) : Prop extends Preserves s t

theorem Held.trans (a : Held s t) (b : Held t u) : Held s u :=
  ⟨a.toPreserves.trans b.toPreserves⟩

structure Passed (ctx : Context) (l : Caller.Layout) (v : Input) (caller s t : CPU) : Prop
    extends Step ctx l v caller s t where
  index : t.reg 24 = s.reg 24

theorem Passed.trans (a : Passed ctx l v caller s t) (b : Passed ctx l v caller t u) :
    Passed ctx l v caller s u :=
  ⟨a.toStep.trans b.toStep,b.index.trans a.index⟩

theorem Held.passed (a : Held s t) (stack : t.reg 2 = s.reg 2)
    (e : Caller.Effect l v (frame caller) s.mem t.mem)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Passed ctx l v caller s t :=
  ⟨⟨⟨a.toPreserves.baseRegs,stack,(e.scheduled ctx.parent).progress space held
      (Initialize.split space.room) (by change 40 ≤ 160;decide)⟩⟩,
    a.index⟩

theorem Current.child (d : Current l v caller s)
    (sp : t.reg 2 = s.reg 2) :
    t.reg 2 = (frame caller).child := by
  rw [sp,d.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

#print axioms Held.trans
#print axioms Passed.trans
#print axioms Held.passed
#print axioms Current.child
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail
