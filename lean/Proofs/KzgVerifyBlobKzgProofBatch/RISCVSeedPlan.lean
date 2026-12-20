import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}

structure AccessPlan (ctx : Context) (l : Caller.Layout) (v : Input) (s : CPU) : Prop where
  test : GateAccess ctx s
  first : 0 < v.blobs.size → CopyAccess ctx l v (branch s)
  powers : 0 < v.blobs.size → WeightStage.AccessPlan ctx l v false 1 (out (branch s))

def AccessPlan.support (plan : AccessPlan ctx l v s)
    (d : Records.Current l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (pc : s.pc = ctx.base + 600#64)
    (random : Transcript.Randomized v (l.scratch v) s.mem a) :
    Support ctx v (l.scratch v) s := by
  have g := enter d valid space pc plan.test
  let start := fun pos => g.begin d space held pos (plan.first pos)
  refine ⟨g,start,?_⟩
  intro pos
  have current := d.advance g.movement space held
  have first := (start pos).launch valid space held current pos
  have write := ((start pos).effect valid.ready pos).2.2
  have initial := Weights.Progress.one (g.keeps random) valid.ready pos write
  exact (plan.powers pos).support first space held valid (a := a) initial

variable {trace : Trace}

theorem Run.movement (h : Run ctx v (l.scratch v) a s trace f)
    (d : Records.Current l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) : Movement ctx l v entry s f := by
  cases h with
  | empty _ guard _ => exact guard.movement
  | filled pos guard copy loop =>
    have m : Movement ctx l v entry s (branch s) := guard.movement
    have c := d.advance m space held
    have b := copy.movement valid space held c pos
    have tail := loop.run.movement (c.advance b space held) space held valid
    exact (m.trans b).trans tail

#print axioms AccessPlan.support
#print axioms Run.movement
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
