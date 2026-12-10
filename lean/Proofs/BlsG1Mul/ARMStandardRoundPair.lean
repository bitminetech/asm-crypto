import Proofs.BlsG1Mul.ARMStandardAfterSelect
import Proofs.BlsG1Mul.ARMControlTrace
import Proofs.BlsG1Mul.ARMStandardInitTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.BlsG1Mul.ARM64 (outerLatch_observes mulLatch afterMulLatch)
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (Fp G1)

def roundSteps : Nat :=
  (3 + BlsG1Double.Standard.ARM64.stepsBound) + initCode.length +
    (selectionSteps + (4 + BlsG1Add.Standard.ARM64.stepsBound)) + mulLatch.length

theorem round_pair {base : Word} {s t : State} {p q accS accT : G1 Fp} (i : Fin 256)
    (pcS : s.pc = base+136#64) (pcT : t.pc = base+136#64)
    (stack : s.sp = t.sp) (output : s.readReg64 .x19 = t.readReg64 .x19)
    (point : s.readReg64 .x20 = t.readReg64 .x20) (scalar : s.readReg64 .x22 = t.readReg64 .x22)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (countS : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (countT : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (workS : Workspace s) (workT : Workspace t) (doubleS : DoubleCode base s) (doubleT : DoubleCode base t)
    (addS : AddCode base s) (addT : AddCode base t) (resS : SelectionResources s) (resT : SelectionResources t)
    (currentS : pointValue s.mem s.sp = coordinates accS) (currentT : pointValue t.mem t.sp = coordinates accT)
    (originalS : pointValue s.mem (s.readReg64 .x20) = coordinates p)
    (originalT : pointValue t.mem (t.readReg64 .x20) = coordinates q) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = roundSteps ∧
      RoundOutcome base s a i p accS ∧ RoundOutcome base t b i q accT := by
  obtain ⟨d,e,evD,pathD,pathE,countD,rd,re,valD,valE⟩ := double_group_pair pcS pcT stack loadedS loadedT liveS liveT
    doubleS doubleT addS addT workS workT currentS currentT
  have postS := post_double i pcS loadedS pathD resS originalS rd valD
  have postT := post_double i pcT loadedT pathE resT originalT re valE
  have prepS := Child.prepared .double pcS
  have prepT := Child.prepared .double pcT
  have dpc : d.pc = e.pc := (rd.returned.returns.trans prepS.link).trans (re.returned.returns.trans prepT.link).symm
  have dsp : d.sp = e.sp := (rd.returned.stack.trans prepS.stack).trans (stack.trans (re.returned.stack.trans prepT.stack).symm)
  have initTrace := init_public dpc dsp postS.grants postT.grants
  have stackI := postS.stack.trans (stack.trans postT.stack.symm)
  have outputI := postS.r19.trans (output.trans postT.r19.symm)
  have pointI := postS.r20.trans (point.trans postT.r20.symm)
  have scalarI := postS.r22.trans (scalar.trans postT.r22.symm)
  obtain ⟨a,b,evA,pathA,pathB,countA,sa,sb⟩ := select_add_pair i postS.pc postT.pc stackI outputI pointI scalarI
    (postS.path.keeps_code loadedS) (postT.path.keeps_code loadedT) postS.live postT.live
    (postS.r21.trans countS) (postT.r21.trans countT) postS.work postT.work postS.doubleCode postT.doubleCode
    postS.addCode postT.addCode postS.resources postT.resources postS.value postT.value postS.original postT.original postS.infinity postT.infinity
  have finishS := after_select i loadedS countS resS postS sa pathA
  have finishT := after_select i loadedT countT resT postT sb pathB
  have latch_fields {x z out : State} {ev : List Crypto.ARM64.Imported.InstructionObservation} {r acc : G1 Fp}
      (post : PostDouble base x z ev i r acc) (sel : SelectOutcome base (initZ z) out i r acc.double)
      (count : x.readReg64 .x21 = BitVec.ofNat 64 i.val) :
      out.pc = base+308#64 ∧ out.sp = x.sp ∧ out.readReg64 .x21 = BitVec.ofNat 64 i.val := by
    have prep := Child.prepared .add (base := base) (s := chosen (initZ z)) (by rw [sel.selection.pc,post.pc,BitVec.add_assoc]; rfl)
    have regs := child_return_saved .add (chosen (initZ z)) out sel.returned
    exact ⟨sel.returned.returns.trans prep.link,
      (sel.returned.stack.trans (prep.stack.trans sel.selection.stack)).trans post.stack,
      (regs.2.2.1.trans sel.selection.index).trans (post.r21.trans count)⟩
  have la := latch_fields postS sa countS
  have lb := latch_fields postT sb countT
  have latchTrace : decodedEvents mulLatch a = decodedEvents mulLatch b := by
    rw [outerLatch_observes a i la.2.2,outerLatch_observes b i lb.2.2,la.1,lb.1,la.2.1,lb.2.1,stack]
  refine ⟨afterMulLatch a,afterMulLatch b,(evD ++ decodedEvents initCode d) ++ evA ++ decodedEvents mulLatch a,
    finishS.1,?_,?_,finishS.2,finishT.2⟩
  · rw [initTrace,latchTrace]
    exact finishT.1
  · simp only [roundSteps, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length, countD, countA]

#print axioms round_pair
end Crypto.BlsG1Mul.ARM64.Standard
