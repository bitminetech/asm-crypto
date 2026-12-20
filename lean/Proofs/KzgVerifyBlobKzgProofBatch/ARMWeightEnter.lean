import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightCycle

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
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
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

structure StartAccess (ctx : Context) (p : Bool) (s : State) : Prop extends Records.Installed ctx s where
  read : WeightArgs.Granted p s

theorem Position.start (d : Position ctx l v caller p i s) (g : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size s)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (lt : i < v.blobs.size) (a : StartAccess ctx p (tested p s)) :
    WeightArgs.Start p (l.scratch v) v.blobs.size i ctx.profile ctx.base (tested p s) := by
  have m : Movement ctx l v caller s (tested p s) := testMovement g
  have c := d.toCurrent.advance m space held
  have pos := g.state.1
  rw [if_pos lt,BitVec.add_assoc] at pos
  have idx : s.readReg64 .x26 = BitVec.ofNat 64 i := by rw [← d.index];simp
  refine ⟨d.positive,?_,?_,fun _ => c.tables.columns.zs,fun _ => c.tables.columns.products,
    fun _ => c.tables.positions.scratch,a.read,a.profile,?_,a.code,?_⟩
  · rw [tested,Loops.branch]
    exact idx
  · cases p
    · exact d.pointer g rfl
    · exact c.tables.columns.powers
  · cases p <;> exact pos
  · rw [tested,Loops.branch]
    exact d.live

#print axioms Position.start
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
