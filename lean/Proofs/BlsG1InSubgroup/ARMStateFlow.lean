import Proofs.BlsG1InSubgroup.ARMFront
import Proofs.BlsG1InSubgroup.ARMProbePair

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Double (decode readPoint onCurve)
open Crypto.BlsFp2Mul (fieldRegion fieldValue read_field_agree)
open Crypto.BlsG1Add.ARM64 (boolWord)
open EthLib.Cryptography.Bls (Fp G1)

theorem ProtectedReturn.keep {base : Word} {initial s t : State} {events}
    (old : ProtectedReturn base initial s)
    (path : LinkedExecution (wrapperImageAt base) s events t)
    (sp : t.sp = s.sp) (result : t.readReg64 .x20 = s.readReg64 .x20)
    (frame : ∀ a, ¬ (workingStack initial).Contains a → t.mem.cells a = s.mem.cells a) :
    ProtectedReturn base initial t := by
  refine ⟨old.stackValid, old.resultValid, old.resultStack, old.stackRead, sp.trans old.positioned,
    result.trans old.resultPointer, ?_, path.keeps_code old.code, ?_, ?_⟩
  · change ((t.sp &&& 15#64) == 0#64) = true
    rw [sp]
    exact old.aligned
  · intro a saved
    exact (frame a (fun hit => saved_away old.stackValid a ⟨hit, saved⟩)).trans (old.saved a saved)
  · intro a outside
    exact (frame a (fun hit => outside (working_inside old.stackValid a hit))).trans (old.frame a outside)

theorem FieldPlanContext.keep {base : Word} {initial s t : State} {events}
    (old : FieldPlanContext base initial s)
    (path : LinkedExecution (wrapperImageAt base) s events t)
    (sp : t.sp = s.sp) (source : t.readReg64 .x19 = s.readReg64 .x19)
    (frame : ∀ a, ¬ (workingStack initial).Contains a → t.mem.cells a = s.mem.cells a) :
    FieldPlanContext base initial t := by
  have outside (a : Word) (away : ¬ (fullStack initial).Contains a) :=
    frame a (fun hit => away (working_inside old.memory.stackValid a hit))
  refine ⟨sp.trans old.position, source.trans old.source, path.keeps_code old.loaded, old.memory.after path,
    old.mulResources.after path outside, old.addResources.after path outside, ?_, ?_, old.betaAligned, old.codeAligned⟩
  · change ((t.sp &&& 15#64) == 0#64) = true
    rw [sp]
    exact old.stackAligned
  · rw [source]
    exact old.inputAligned

theorem beta_after {base : Word} {initial s t : State}
    (context : FieldPlanContext base initial s)
    (old : fieldValue s.mem (betaLiteral base).base = BlsFp6Mul.fromFp G1.beta)
    (frame : ∀ a, ¬ (workingStack initial).Contains a → t.mem.cells a = s.mem.cells a) :
    fieldValue t.mem (betaLiteral base).base = BlsFp6Mul.fromFp G1.beta := by
  have valid : (fieldRegion (betaLiteral base).base).Valid := context.memory.betaValid
  have eq := read_field_agree _ valid (fun a hit => frame a (fun inside =>
    context.memory.betaAway a ⟨working_inside context.memory.stackValid a inside, hit⟩))
  exact (congrArg BlsFpNeg.Words.value eq).trans old

theorem start_scalar_pair {base : Word} {initial s t : State} {events}
    (entry : InitialResources base initial) (ctx : FieldPlanContext base initial s)
    (auth : ScalarAuthority base initial s) (prot : ProtectedReturn base initial s)
    (path : LinkedExecution (wrapperImageAt base) s events t) (probe : ProbeResult base .original s t) :
    ScalarPairEntry base initial t ∧ FieldPlanContext base initial t ∧ ProtectedReturn base initial t ∧
      t.readReg64 .x21 = boolWord (inputPoint initial).isInfinity := by
  have point := input_read_only ctx.memory ctx.source prot.frame
  have valid : BlsG1Neg.Valid (readPoint s.mem (s.readReg64 .x19)) := point.symm ▸ entry.canonical
  have curve : onCurve (decode (readPoint s.mem (s.readReg64 .x19))) := point.symm ▸ entry.curve
  have pBit : ((BlsFpNeg.ARM64.readWords s.mem (Probe.input.address s)).value == 0) =
      (decode (readPoint s.mem (s.readReg64 .x19))).isInfinity := point_infinity_bit valid
  have ready := ctx.readonly path probe.effect.mem probe.effect.sp probe.input
  have next := prot.keep path probe.effect.sp probe.output (fun a _ =>
    congrArg (fun m : Arm64.Memory => m.cells a) probe.effect.mem)
  have scalar := auth.after entry.doubleAway path probe.effect.sp (fun a _ =>
    congrArg (fun m : Arm64.Memory => m.cells a) probe.effect.mem)
  refine ⟨⟨probe.pc, probe.live, ready.loaded, ready.position, ready.source, scalar, ?_, ?_, entry.doubleAway⟩,
    ready, next, ?_⟩
  · rw [probe.effect.mem, probe.input]; exact valid
  · rw [probe.effect.mem, probe.input]; exact curve
  · have bit : t.readReg64 .x21 = boolWord ((BlsFpNeg.ARM64.readWords s.mem (Probe.input.address s)).value == 0) :=
      probe.flag
    rw [bit, pBit, point]
    rfl

end Crypto.BlsG1InSubgroup.ARM64
