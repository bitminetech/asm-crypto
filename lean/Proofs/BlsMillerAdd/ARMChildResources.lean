import Proofs.BlsMillerAdd.ARMChildBounds

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace Crypto.BlsMillerAdd.ARM64

open Crypto.Poly1305 (Word)
open Arm64 (State)
open Crypto.BlsMiller (Inputs Layout PlanExecution)
open Crypto.BlsMiller.ARM64 (sumAnchor sum_mul sum_square sum_one)

variable {base : Word} {child : State} {l : Layout} {own : Nat}

noncomputable def SumSite.resources (a : SumSite base l own child) {m n : Arm64.Memory}
    (steps : PlanExecution l stages m n) (h : Inputs l m) (stage : Staged l n child.mem) :
    BlsG2Add.ARM64.Resources (sumAnchor base) := by
  have b := a.ctx.bounds
  have v := b.space.valid
  have pool := (sum_mul base).1
  have squared := (sum_mul base).2
  have const := a.ctx.one rfl
  refine {
    cpu := child
    pc := a.pc
    live := a.live
    code := fun i => a.ctx.code (.sum rfl i)
    codeValid := fun i => b.codeValid (.sum rfl i)
    poolValid := by rw [pool]; exact b.poolValid
    squaredValid := by rw [squared]; exact b.squaredValid
    stackValid := by rw [a.stack]; exact b.space.spill_ok
    sourceValid := fun side => by rw [a.input]; exact staged_valid v side
    outputValid := by rw [a.dest]; exact v.valid .state
    disjoint := fun side => by rw [a.dest,a.input]; exact (child_separation v side).2.1
    stackSource := fun side => by rw [a.stack,a.input]; exact (child_separation v side).1
    stackOutput := by rw [a.stack,a.dest]; exact v.spill .state
    stackPool := by rw [pool]; exact a.stack_fixed b.poolFixed
    stackSquared := by rw [squared]; exact a.stack_fixed b.squaredFixed
    stackCode := fun i => a.stack_fixed (b.codeFixed (.sum rfl i))
    outPool := by rw [pool]; exact a.out_fixed b.poolFixed
    outSquared := by rw [squared]; exact a.out_fixed b.squaredFixed
    outCode := fun i => a.out_fixed (b.codeFixed (.sum rfl i))
    readSource := fun side => by
      rw [a.input]
      exact fun p hit => a.ctx.memory.reads p (.inr (.inr
        (b.space.toGeometry.work_inside b.space.toExtents p (staged_inside v side p hit))))
    readPool := by rw [pool]; exact a.ctx.readPool
    readSquared := by rw [squared]; exact a.ctx.readSquared
    readStack := fun p hit => a.ctx.memory.reads p (.inr (.inr (a.stack_owned p hit)))
    writeStack := fun p hit => a.ctx.memory.writes p (.inr (.inr (a.stack_owned p hit)))
    writeOutput := by rw [a.dest]; exact fun p hit => a.ctx.memory.writes p (.inl hit)
    aligned := a.sp_aligned
    alignedReturn := a.link_aligned
    alignedSource := a.aligned
    alignedOutput := by rw [a.dst]; exact b.aligned.bank .state
    canonical := a.canonical steps h stage
    modulusMatches := by rw [pool]; exact a.ctx.modulus
    inverseMatches := by rw [pool]; exact a.ctx.inverse
    squaredMatches := by rw [squared]; exact a.ctx.squared
    alignedBase := a.base_aligned
    squarePoolValid := fun op => by rw [sum_square]; exact b.squareValid op
    stackSquarePool := fun op => by rw [sum_square]; exact a.stack_fixed (b.squareFixed op)
    outSquarePool := fun op => by rw [sum_square]; exact a.out_fixed (b.squareFixed op)
    readSquarePool := fun op => by rw [sum_square]; exact a.ctx.readSquare op
    squareModuli := fun op => by rw [sum_square]; exact a.ctx.squareModulus op
    squareInverse := by rw [sum_square]; exact a.ctx.squareInverse
    oneValid := by rw [sum_one]; exact const.valid
    stackOne := by rw [sum_one]; exact a.stack_fixed const.fixed
    outOne := by rw [sum_one]; exact a.out_fixed const.fixed
    readOne := by rw [sum_one]; exact a.ctx.readOne rfl
    oneMatches := by rw [sum_one]; exact const.value
  }

#print axioms SumSite.resources


end Crypto.BlsMillerAdd.ARM64
