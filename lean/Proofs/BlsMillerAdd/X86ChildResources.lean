import Proofs.BlsMillerAdd.X86ChildCode

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsMiller (Inputs Layout PlanExecution below)
open Crypto.BlsMiller.X86_64 (sum_table sum_one)
open Crypto.BlsG2Add.X86_64 (linkRegion)

variable [FeatureProfile] {start child : Cpu} {auth : Authority} {l : Layout} {own : Nat}

noncomputable def SumSite.resources (a : SumSite start auth l own child)
    (room : 1976 + 8 ≤ l.spill.bytes) {m n : Arm64.Memory}
    (steps : PlanExecution l stages m n) (h : Inputs l m) (stage : Staged l n (byteView child.mem)) :
    BlsG2Add.X86_64.Resources child.rip := by
  have b := a.ctx.bounds
  have v := b.space.valid
  have pool : BlsG2Add.X86_64.poolRegion child.rip =
      BlsMiller.X86_64.arithmeticPool true start .multiply := sum_table a.pc .multiply
  have const := a.ctx.one rfl
  have small : 8 + 0 ≤ l.spill.bytes := by omega
  have stk := b.space.below_spill room (by decide)
  have lnk := b.space.below_spill small (by decide)
  refine {
    cpu := child
    authority := auth
    pc := rfl
    live := a.live
    code := fun i => by rw [address_eq a.pc]; exact a.ctx.code (.sum rfl i)
    codeExtent := fun i => by rw [a.region]; exact b.codeValid (.sum rfl i)
    executeCode := fun i => (a.rights i).code
    sourceValid := fun side => by rw [a.input]; exact staged_valid v side
    outputValid := by rw [a.dest]; exact v.valid .state
    stackValid := by rw [a.stack]; exact b.space.below_valid room (by decide)
    poolValid := by rw [pool]; exact b.arithmeticValid .multiply
    linkValid := by rw [a.return_slot]; exact b.space.below_valid small (by decide)
    arithmeticValid := fun op => by rw [sum_table a.pc]; exact b.arithmeticValid op
    stackArithmetic := fun op => by rw [sum_table a.pc]; exact a.stack_fixed room (b.arithmeticFixed op)
    outArithmetic := fun op => by rw [sum_table a.pc]; exact a.out_fixed (b.arithmeticFixed op)
    readArithmetic := fun op => by rw [sum_table a.pc]; exact a.ctx.readArithmetic op
    arithmeticModulus := fun op => by rw [sum_table a.pc]; exact a.ctx.arithmetic op
    stackSource := fun side => by
      rw [a.stack,a.input]
      exact fun p hit => (child_separation v side).1 p ⟨stk p hit.1,hit.2⟩
    stackOutput := by
      rw [a.stack,a.dest]
      exact fun p hit => v.spill .state p ⟨stk p hit.1,hit.2⟩
    stackLink := by rw [a.stack,a.return_slot]; exact b.space.below_link room (by decide)
    stackPool := by rw [pool]; exact a.stack_fixed room (b.arithmeticFixed .multiply)
    stackCode := fun i => by rw [a.region]; exact a.stack_fixed room (b.codeFixed (.sum rfl i))
    outLink := by
      rw [a.dest,a.return_slot]
      exact fun p hit => v.spill .state p ⟨lnk p hit.2,hit.1⟩
    outPool := by rw [pool]; exact a.out_fixed (b.arithmeticFixed .multiply)
    outCode := fun i => by rw [a.region]; exact a.out_fixed (b.codeFixed (.sum rfl i))
    disjoint := fun side => by rw [a.dest,a.input]; exact (child_separation v side).2.1
    readSource := fun side => by
      rw [a.input]
      exact fun p hit => a.ctx.memory.reads p (.inr (.inr
        (b.space.toGeometry.work_inside b.space.toExtents p (staged_inside v side p hit))))
    readPool := by rw [pool]; exact a.ctx.readArithmetic .multiply
    readLink := by
      rw [a.return_slot]
      exact fun p hit => a.ctx.memory.reads p (.inr (.inr (b.space.below_stack small (by decide) p hit)))
    readStack := fun p hit => a.ctx.memory.reads p (.inr (.inr (a.stack_owned room p hit)))
    writeStack := fun p hit => a.ctx.memory.writes p (.inr (.inr (a.stack_owned room p hit)))
    writeOutput := by rw [a.dest]; exact fun p hit => a.ctx.memory.writes p (.inl hit)
    alignedStack := a.sp_aligned
    alignedSource := a.aligned
    alignedOutput := by rw [a.dst]; exact b.aligned.bank .state
    returnCanonical := by
      rw [linkRegion]
      change X86.canonical (child.mem.readSize .q (child.regs.get .rsp)) = true
      rw [a.link]
      exact ((a.ctx.codeRights (.piece .main ())).code 489 heads.2.2).1
    calleeCanonical := fun t _ => a.callee t.callee
    doubleCanonical := a.double_valid
    doubleReturnCanonical := ((a.rights .wrapper).code 1260 sum_length).1
    resumeCanonical := a.resume_valid
    canonicalInput := a.canonical steps h stage
    modulusMatches := by rw [pool]; exact a.ctx.arithmetic .multiply
    inverseMatches := by rw [pool]; exact a.ctx.inverse
    oneValid := by rw [sum_one a.pc]; exact const.valid
    stackOne := by rw [sum_one a.pc]; exact a.stack_fixed room const.fixed
    outOne := by rw [sum_one a.pc]; exact a.out_fixed const.fixed
    readOne := by rw [sum_one a.pc]; exact a.ctx.readOne rfl
    oneMatches := by rw [sum_one a.pc]; exact const.value
  }

#print axioms SumSite.resources


end Crypto.BlsMillerAdd.X86_64
