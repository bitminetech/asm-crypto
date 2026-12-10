import Proofs.BlsG1InSubgroup.ARMCompareX
import Proofs.BlsG1InSubgroup.ARMCompareSuffix

set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.ARM64 (boolWord)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open EthLib.Cryptography.Bls (Fp G1)

structure ComparisonEntry (base : Word) (initial s : State) (p t : G1 Fp) : Prop where
  ctx : FieldPlanContext base initial s
  values : Realizes base s (initialValues p t)
  pc : s.pc = base + 176#64
  live : s.status = .Running
  write : s.mem.canWrite (s.readReg64 .x20) 8 = true
  infinity : s.readReg64 .x21 = boolWord p.isInfinity
  finite : s.readReg64 .x22 = boolWord (!t.isInfinity)

structure ComparisonExit (base : Word) (initial s t : State) (prior : Arm64.Memory) (p q : G1 Fp) : Prop where
  stored : t.mem = prior.write64 (s.readReg64 .x20) (boolWord (comparison p q))
  pc : t.pc = base + 500#64
  sp : t.sp = s.sp
  live : t.status = .Running
  zero : t.readReg64 .x0 = 0
  frame : ∀ p, ¬ (workingStack initial).Contains p → prior.cells p = s.mem.cells p

private theorem x_offsets : contiguous xCalls 176 256 := by simp [contiguous, xCalls]
private theorem y_offsets : contiguous yCalls 352 432 := by simp [contiguous, yCalls]

private theorem finish_comparison {base : Word} {initial s x xTest y : State} {p q : G1 Fp}
    (entry : ComparisonEntry base initial s p q)
    (xPlan : FieldPlanResult base 256 (xValues p q) initial s x)
    (xCheck : XStage base initial x xTest p q)
    (yPlan : FieldPlanResult base 432 (yValues p q) initial xTest y)
    (write : y.mem.canWrite (y.readReg64 .x20) 8 = true)
    (read : Reads y.mem (Probe.sum.address y)) :
    ∃ out, LinkedExecution (wrapperImageAt base) y (decodedEvents (StartProbe.sum.code ++ resultTail) y) out ∧
      ComparisonExit base initial s out y.mem p q := by
  have dst := yPlan.output.trans (xCheck.dst.trans xPlan.output)
  have eqY : ((readWords y.mem (Probe.sum.address y)).value == 0) = _ := checked_y yPlan.values
  have xBit : y.readReg64 .x22 = boolWord (!q.isInfinity && compareX p q) := by
    rw [yPlan.guard, xCheck.guard, xPlan.guard, entry.finite, bool_and]
  have infinity : y.readReg64 .x21 = boolWord p.isInfinity :=
    yPlan.infinity.trans (xCheck.infinity.trans (xPlan.infinity.trans entry.infinity))
  obtain ⟨out, trace, tail, stored, obs⟩ :=
    finish_membership yPlan.pc yPlan.ready.loaded yPlan.live write read infinity xBit
  refine ⟨out, obs ▸ tail, ⟨?_, stored.pc, stored.stack.trans (yPlan.sp.trans (xCheck.frame.sp.trans xPlan.sp)),
    stored.live, stored.status, ?_⟩⟩
  · rw [stored.memory, dst, eqY]
    rfl
  · intro a outside
    exact (yPlan.frame a outside).trans ((congrArg (fun m : Arm64.Memory => m.cells a) xCheck.frame.mem).trans
      (xPlan.frame a outside))

theorem compare_paired {base : Word} {initialS initialT s t : State} {p q pOther qOther : G1 Fp}
    (a : ComparisonEntry base initialS s p q) (b : ComparisonEntry base initialT t pOther qOther)
    (sp : s.sp = t.sp) (src : s.readReg64 .x19 = t.readReg64 .x19)
    (dst : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ outS outT priorS priorT events, events.length = 4224 ∧
      LinkedExecution (wrapperImageAt base) s events outS ∧
      LinkedExecution (wrapperImageAt base) t events outT ∧
      ComparisonExit base initialS s outS priorS p q ∧ ComparisonExit base initialT t outT priorT pOther qOther := by
  obtain ⟨xS, xT, first, firstCount, firstS, firstT, xPlanS, xPlanT⟩ :=
    paired_field_plan xCalls (fun step h => List.mem_append_left _ h) x_offsets
      (x_evaluation p q) (x_evaluation pOther qOther) a.ctx b.ctx a.values b.values a.pc b.pc a.live b.live sp src
  obtain ⟨xTestS, compareS, xCheckS⟩ := x_stage xPlanS.ready xPlanS.values xPlanS.pc xPlanS.live
  obtain ⟨xTestT, compareT, xCheckT⟩ := x_stage xPlanT.ready xPlanT.values xPlanT.pc xPlanT.live
  have compareTrace := x_stage_trace xPlanS.ready xPlanT.ready (xPlanS.pc.trans xPlanT.pc.symm)
    (xPlanS.sp.trans (sp.trans xPlanT.sp.symm))
  have spS := xCheckS.frame.sp.trans xPlanS.sp
  have spT := xCheckT.frame.sp.trans xPlanT.sp
  have srcS := xCheckS.src.trans xPlanS.input
  have srcT := xCheckT.src.trans xPlanT.input
  obtain ⟨yS, yT, last, lastCount, lastS, lastT, yPlanS, yPlanT⟩ :=
    paired_field_plan yCalls (fun step h => List.mem_append_right _ h) y_offsets
      (y_evaluation p q) (y_evaluation pOther qOther) xCheckS.ctx xCheckT.ctx xCheckS.values xCheckT.values
      xCheckS.pc xCheckT.pc xCheckS.live xCheckT.live
      (spS.trans (sp.trans spT.symm)) (srcS.trans (src.trans srcT.symm))
  have readyS := (firstS.append compareS).append lastS
  have readyT := (firstT.append (compareTrace ▸ compareT)).append lastT
  have dstS := yPlanS.output.trans (xCheckS.dst.trans xPlanS.output)
  have dstT := yPlanT.output.trans (xCheckT.dst.trans xPlanT.output)
  have readS : Reads yS.mem (Probe.sum.address yS) := plan_slot_read yPlanS.ready 144 (by decide)
  have readT : Reads yT.mem (Probe.sum.address yT) := plan_slot_read yPlanT.ready 144 (by decide)
  have writeS : yS.mem.canWrite (yS.readReg64 .x20) 8 = true := by rw [dstS, path_write readyS]; exact a.write
  have writeT : yT.mem.canWrite (yT.readReg64 .x20) 8 = true := by rw [dstT, path_write readyT]; exact b.write
  obtain ⟨outS, tailS, resultS⟩ := finish_comparison a xPlanS xCheckS yPlanS writeS readS
  obtain ⟨outT, tailT, resultT⟩ := finish_comparison b xPlanT xCheckT yPlanT writeT readT
  have sameSuffix := suffix_trace readS readT writeS writeT (yPlanS.pc.trans yPlanT.pc.symm)
    ((yPlanS.sp.trans spS).trans (sp.trans (yPlanT.sp.trans spT).symm))
    (dstS.trans (dst.trans dstT.symm))
  refine ⟨outS, outT, _, _, _, ?_, readyS.append tailS, readyT.append (sameSuffix ▸ tailT), resultS, resultT⟩
  simp only [List.length_append, firstCount, lastCount, decodedEvents_length]
  decide +kernel

end Crypto.BlsG1InSubgroup.ARM64
