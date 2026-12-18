import Proofs.BlsMillerAdd.RISCVChildBounds

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1100000
namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsMiller (Inputs Layout PlanExecution Fixed)
open Crypto.BlsMiller.RISCV64 (sum_table sum_one sum_addr arithmeticPool oneRegion
  read_window write_window ReadWindow WriteWindow)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2Add (source)
open Crypto.BlsG2Add.RISCV64 (layout stackRegion poolRegion)

variable {start child : CPU} {l : Layout} {own : Nat}

theorem SumSite.source_right (a : SumSite start l own child) (side : Bool) :
    ReadWindow (pointRegion (source (BlsG2Add.RISCV64.layout child) side)) child.mem := by
  have b := a.ctx.bounds.space
  refine read_window ?_ (a.aligned side) ?_
  · rw [a.input]
    exact staged_valid b.valid side
  · rw [a.input]
    intro p hit
    exact a.ctx.memory.reads p (.inr (.inr (b.toGeometry.work_inside b.toExtents p
      (staged_inside b.valid side p hit))))

theorem SumSite.stack_rights (a : SumSite start l own child) :
    ReadWindow (BlsG2Add.RISCV64.stackRegion child) child.mem ∧ WriteWindow (BlsG2Add.RISCV64.stackRegion child) child.mem := by
  have b := a.ctx.bounds.space
  have v : (BlsG2Add.RISCV64.stackRegion child).Valid := by
    unfold BlsG2Add.RISCV64.stackRegion
    rw [a.stack]
    exact b.toGeometry.spill_valid b.toExtents
  exact ⟨read_window v a.spill_aligned (fun p hit => a.ctx.memory.reads p
    (.inr (.inr (a.stack_owned p hit)))),write_window v a.spill_aligned
      (fun p hit => a.ctx.memory.writes p (.inr (.inr (a.stack_owned p hit))))⟩

noncomputable def SumSite.resources (a : SumSite start l own child) {m n : Arm64.Memory}
    (steps : PlanExecution l stages m n) (h : Inputs l m) (stage : Staged l n child.mem) :
    BlsG2Add.RISCV64.Resources child.pc := by
  have b := a.ctx.bounds
  have v := b.space.valid
  have pool : poolRegion child = arithmeticPool true start .multiply := sum_table a.pc .multiply
  have fixed := b.arithmeticFixed .multiply
  have const := a.ctx.one rfl
  have st : BlsG2Add.RISCV64.stackRegion child = l.spill := a.stack
  refine {
    cpu := child
    pc := rfl
    placed := a.ctx.placed.sum rfl a.pc
    sourceValid := fun side => by rw [a.input]; exact staged_valid v side
    outputValid := by rw [a.dest]; exact v.valid .state
    stackValid := by rw [st]; exact b.space.toGeometry.spill_valid b.space.toExtents
    poolValid := by rw [pool]; exact b.arithmeticValid .multiply
    codeValid := fun i => by rw [a.code i]; exact b.codeValid _
    arithmeticValid := fun op => by rw [sum_table a.pc op]; exact b.arithmeticValid op
    stackArithmetic := fun op => by rw [sum_table a.pc op]; exact a.stack_fixed (b.arithmeticFixed op)
    outArithmetic := fun op => by rw [sum_table a.pc op]; exact a.out_fixed (b.arithmeticFixed op)
    readArithmetic := fun op => by rw [sum_table a.pc op]; exact a.ctx.readArithmetic op
    arithmeticModulus := fun op => by rw [sum_table a.pc op]; exact a.ctx.arithmetic op
    stackSource := fun side => by rw [st,a.input]; exact (child_separation v side).1
    stackOutput := by rw [st,a.dest]; exact v.spill .state
    stackPool := by rw [pool]; exact a.stack_fixed fixed
    stackCode := fun i => by rw [a.code i]; exact a.stack_fixed (b.codeFixed _)
    outPool := by rw [pool]; exact a.out_fixed fixed
    outCode := fun i => by rw [a.code i]; exact a.out_fixed (b.codeFixed _)
    disjoint := fun side => by rw [a.dest,a.input]; exact (child_separation v side).2.1
    readSource := a.source_right
    readStack := a.stack_rights.1
    readPool := by rw [pool]; exact a.ctx.readArithmetic .multiply
    writeStack := a.stack_rights.2
    writeOutput := by
      rw [a.dest]
      exact write_window (v.valid .state) (b.aligned.bank .state)
        (fun p hit => a.ctx.memory.writes p (.inl hit))
    stackAligned := by rw [a.sp]; exact b.aligned.work
    returnAligned := a.link_aligned
    sourceAligned := a.aligned
    outputAligned := by rw [a.dst]; exact b.aligned.bank .state
    canonical := a.canonical steps h stage
    oneValid := by rw [sum_one a.pc]; exact const.valid
    readOne := by rw [sum_one a.pc]; exact a.ctx.readOne rfl
    stackOne := by rw [sum_one a.pc]; exact a.stack_fixed const.fixed
    outOne := by rw [sum_one a.pc]; exact a.out_fixed const.fixed
    oneMatches := by rw [sum_one a.pc]; exact const.value
    modulusMatches := by rw [pool]; exact a.ctx.arithmetic .multiply
    inverseMatches := by rw [pool]; exact a.ctx.inverse
  }

#print axioms SumSite.resources

#print axioms SumSite.source_right
#print axioms SumSite.stack_rights

end Crypto.BlsMillerAdd.RISCV64
