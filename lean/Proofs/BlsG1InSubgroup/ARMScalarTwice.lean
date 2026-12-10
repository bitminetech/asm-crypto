import Proofs.BlsG1InSubgroup.ARMScalarAfter
import Proofs.BlsG1InSubgroup.ComparisonRepresentative

set_option maxRecDepth 18000
set_option maxHeartbeats 800000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Double (decode onCurve readPoint)
open Crypto.BlsG1Mul.ARM64.Standard (doubleBase stepsBound)
open EthLib.Cryptography.Bls (Fp G1 blsX)

structure ScalarPairEntry (base : Word) (initial s : State) : Prop where
  pc : s.pc = base + 92#64
  live : s.status = .Running
  code : (wrapperImageAt base .wrapper).CodeLoaded s.mem
  position : s.sp = initial.sp - 432#64
  source : s.readReg64 .x19 = initial.readReg64 .x0
  authority : ScalarAuthority base initial s
  canonical : BlsG1Neg.Valid (readPoint s.mem (s.readReg64 .x19))
  curve : onCurve (decode (readPoint s.mem (s.readReg64 .x19)))
  doubleAway : ∀ op,
    (fullStack initial).Disjoint (BlsG1Double.Standard.ARM64.constantPool (doubleBase (scalarBase base)) op)

structure ScalarPairResult (base : Word) (initial s t : State) : Prop where
  pc : t.pc = base + 124#64
  sp : t.sp = s.sp
  live : t.status = .Running
  src : t.readReg64 .x19 = s.readReg64 .x19
  dst : t.readReg64 .x20 = s.readReg64 .x20
  infinity : t.readReg64 .x21 = s.readReg64 .x21
  canonical : BlsG1Neg.Valid (readPoint t.mem t.sp)
  curve : onCurve (decode (readPoint t.mem t.sp))
  result : comparison (decode (readPoint s.mem (s.readReg64 .x19))) (decode (readPoint t.mem t.sp)) =
    G1.inSubgroup (decode (readPoint s.mem (s.readReg64 .x19)))
  frame : ∀ a, ¬ (workingStack initial).Contains a → t.mem.cells a = s.mem.cells a

private theorem twice_facts {base : Word} {initial s mid t : State}
    (entry : ScalarPairEntry base initial s) (first : ScalarStageFacts false base initial s mid)
    (second : ScalarStageFacts true base initial mid t) :
    ScalarPairResult base initial s t := by
  have sp := second.sp.trans first.sp
  let p := decode (readPoint s.mem (s.readReg64 .x19))
  let q := decode (readPoint mid.mem (s.sp + 144#64))
  let prod := decode (readPoint t.mem (mid.sp + 0#64))
  have output : mid.sp + 0#64 = t.sp := (BitVec.add_zero _).trans second.sp.symm
  have writePoint : readPoint t.mem (mid.sp+0#64) = readPoint t.mem t.sp :=
    congrArg (readPoint t.mem) output
  have sameQ : decode (readPoint mid.mem (mid.sp+144#64)) = q :=
    congrArg (fun a : Word => decode (readPoint mid.mem (a+144#64))) first.sp
  have qOn : onCurve q := first.curve
  have prodOn : onCurve prod := second.curve
  have qCorrect : G1.projectiveEq q (p.mulNat blsX) = true := first.represent
  have prodActual : G1.projectiveEq prod ((decode (readPoint mid.mem (mid.sp+144#64))).mulNat blsX) = true :=
    second.represent
  have prodCorrect : G1.projectiveEq prod (q.mulNat blsX) = true :=
    (congrArg (fun a : G1 Fp => G1.projectiveEq prod (G1.mulNat a blsX)) sameQ).symm.trans prodActual
  have calculated := comparison_two_projective_products p q prod entry.curve qOn prodOn qCorrect prodCorrect
  have rep := congrArg decode writePoint
  refine ⟨second.pc, sp, second.live, second.input.trans first.input,
    second.output.trans first.output, second.infinity.trans first.infinity,
    writePoint ▸ second.valid, rep ▸ prodOn, ?_, fun a h => (second.frame a h).trans (first.frame a h)⟩
  exact (congrArg (comparison p) rep).symm.trans calculated

theorem scalar_twice_paired {base : Word} {initialS initialT s t : State}
    (a : ScalarPairEntry base initialS s) (b : ScalarPairEntry base initialT t)
    (sp : s.sp = t.sp) (src : s.readReg64 .x19 = t.readReg64 .x19) :
    ∃ outS outT trace, trace.length = 2 * (4 + stepsBound) ∧
      LinkedExecution (wrapperImageAt base) s trace outS ∧
      LinkedExecution (wrapperImageAt base) t trace outT ∧
      ScalarPairResult base initialS s outS ∧ ScalarPairResult base initialT t outT := by
  have stageA := scalar_invocation a.authority (entered_scalar (again := false) a.pc) a.position a.source
    a.live a.canonical a.curve
  have stageB := scalar_invocation b.authority (entered_scalar (again := false) b.pc) b.position b.source
    b.live b.canonical b.curve
  obtain ⟨midS, midT, first, lenFirst, runFirstS, runFirstT, firstS, firstT⟩ :=
    scalar_stage_paired (again := false) a.pc b.pc a.code b.code stageA stageB a.position b.position
      a.authority.memory.stackValid b.authority.memory.stackValid sp src
  have mS := a.authority.after a.doubleAway runFirstS firstS.sp firstS.frame
  have mT := b.authority.after b.doubleAway runFirstT firstT.sp firstT.frame
  have positionS := firstS.sp.trans a.position
  have positionT := firstT.sp.trans b.position
  have sourceS := firstS.input.trans a.source
  have sourceT := firstT.input.trans b.source
  have stageC := scalar_invocation mS (entered_scalar (again := true) firstS.pc) positionS sourceS
    firstS.live (by simpa only [firstS.sp] using firstS.valid)
    (by simpa only [firstS.sp] using firstS.curve)
  have stageD := scalar_invocation mT (entered_scalar (again := true) firstT.pc) positionT sourceT
    firstT.live (by simpa only [firstT.sp] using firstT.valid)
    (by simpa only [firstT.sp] using firstT.curve)
  obtain ⟨outS, outT, last, lenLast, runLastS, runLastT, lastS, lastT⟩ :=
    scalar_stage_paired (again := true) firstS.pc firstT.pc (runFirstS.keeps_code a.code) (runFirstT.keeps_code b.code)
      stageC stageD positionS positionT mS.memory.stackValid mT.memory.stackValid
      (firstS.sp.trans (sp.trans firstT.sp.symm)) (firstS.input.trans (src.trans firstT.input.symm))
  refine ⟨outS, outT, first ++ last, ?_, runFirstS.append runLastS, runFirstT.append runLastT,
    twice_facts a firstS lastS, twice_facts b firstT lastT⟩
  rw [List.length_append, lenFirst, lenLast]
  omega

end Crypto.BlsG1InSubgroup.ARM64
