import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightCycle

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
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
variable {p : Bool} {trace : Trace} {body : Multiply.Log}
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)

structure StartAccess (ctx : Context) (p : Bool) (s : CPU) : Prop extends Records.Installed ctx s where
  read : DataGrants ((WeightArgs.ops p).map core) s

theorem Position.start (d : Position ctx l v caller p i s) (g : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size s)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (lt : i < v.blobs.size) (a : StartAccess ctx p (tested p s)) :
    WeightArgs.Start p (l.scratch v) v.blobs.size i ctx.profile ctx.base (tested p s) := by
  have m : Movement ctx l v caller s (tested p s) := testMovement g
  have c := d.toCurrent.advance m space held
  have pos := g.state.1
  rw [if_pos lt,BitVec.add_assoc] at pos
  have idx : Loops.index (loop p) s = BitVec.ofNat 64 i := by rw [← d.index];simp
  refine ⟨d.positive,?_,?_,fun _ => c.tables.columns.zs,fun _ => c.tables.columns.products,
    fun _ => c.tables.positions.scratch,a.profile,?_,a.code,a.entry,a.read⟩
  · rw [tested,Loops.branch]
    cases p
    · simpa (config := {decide := true}) [CPU.reg,CPU.put,Loops.index] using idx
    · exact idx
  · cases p
    · exact d.pointer g rfl
    · have e := c.tables.columns.powers
      rw [BitVec.add_zero] at e
      exact e
  · cases p <;> exact pos

#print axioms Position.start
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
