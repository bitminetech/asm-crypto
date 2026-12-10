import Proofs.BlsG1Mul.ARMStandardChildTrace
import Proofs.BlsG1Mul.ARMStandardPostDouble
import Proofs.BlsG1Mul.ARMStandardDoubleRound

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Mul.ARM64 (view)

theorem double_ready_pair {base : Word} {s t : State}
    (pcS : s.pc = base+136#64) (pcT : t.pc = base+136#64) (stack : s.sp = t.sp)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : DoubleCode base (Child.double.entered s)) (codeT : DoubleCode base (Child.double.entered t))
    (workS : Workspace (Child.double.entered s)) (workT : Workspace (Child.double.entered t))
    (alignedS : ((Child.double.entered s).readReg64 .lr).toNat % 4 = 0)
    (alignedT : ((Child.double.entered t).readReg64 .lr).toNat % 4 = 0)
    (canonicalS : ∀ i, Crypto.BlsG1Double.inputValue
      (Crypto.BlsG1Double.Standard.ARM64.layout (Child.double.entered s))
      (Child.double.entered s).mem i < Crypto.BlsFpNeg.modulus)
    (canonicalT : ∀ i, Crypto.BlsG1Double.inputValue
      (Crypto.BlsG1Double.Standard.ARM64.layout (Child.double.entered t))
      (Child.double.entered t).mem i < Crypto.BlsFpNeg.modulus) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = 3 + BlsG1Double.Standard.ARM64.stepsBound ∧
      Crypto.BlsG1Double.pointValue a.mem (s.sp+288#64) =
        Crypto.BlsG1Double.reference (Crypto.BlsG1Double.readPoint s.mem s.sp) ∧
      Crypto.BlsG1Double.pointValue b.mem (t.sp+288#64) =
        Crypto.BlsG1Double.reference (Crypto.BlsG1Double.readPoint t.mem t.sp) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.double.entered s) a ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.double.entered t) b ∧
      (∀ p, ¬(doubleScope base (Child.double.entered s)).exclusive p → a.mem.cells p = s.mem.cells p) ∧
      (∀ p, ¬(doubleScope base (Child.double.entered t)).exclusive p → b.mem.cells p = t.mem.cells p) := by
  have prepS := Child.prepared .double pcS
  have prepT := Child.prepared .double pcT
  let x := doubleInvocation prepS (prepS.live.trans liveS) alignedS codeS workS canonicalS
  let y := doubleInvocation prepT (prepT.live.trans liveT) alignedT codeT workT canonicalT
  have seenX : x.cpu = view (doubleScope base (Child.double.entered s)) (Child.double.entered s) := rfl
  have seenY : y.cpu = view (doubleScope base (Child.double.entered t)) (Child.double.entered t) := rfl
  obtain ⟨a,b,smallA,smallB,events,pathA,pathB,viewA,viewB,resultA,resultB,count,frameA,frameB⟩ :=
    double_paired_calls pcS pcT stack loadedS loadedT liveS liveT x y seenX seenY
  have valueA := double_actual_value (Child.double.entered s) a smallA x seenX viewA resultA
  have valueB := double_actual_value (Child.double.entered t) b smallB y seenY viewB resultB
  have retA := restore_child_return (doubleScope base (Child.double.entered s)) (Child.double.entered s) a x.cpu smallA seenX viewA resultA.caller
  have retB := restore_child_return (doubleScope base (Child.double.entered t)) (Child.double.entered t) b y.cpu smallB seenY viewB resultB.caller
  refine ⟨a,b,events,pathA,pathB,count,?_,?_,retA,retB,frameA,frameB⟩
  · have first : (Child.double.entered s).readReg64 .x0 = s.sp := by
      simpa (config := {decide := true}) only [Child.double, ite_false, BitVec.add_zero] using prepS.first
    have second : (Child.double.entered s).readReg64 .x1 = s.sp + 288#64 := by
      simpa (config := {decide := true}) only [Child.double, ite_true] using prepS.second
    change Crypto.BlsG1Double.pointValue a.mem ((Child.double.entered s).readReg64 .x1) =
      Crypto.BlsG1Double.reference (Crypto.BlsG1Double.readPoint (Child.double.entered s).mem ((Child.double.entered s).readReg64 .x0)) at valueA
    rw [first,second,prepS.memory] at valueA
    exact valueA
  · have first : (Child.double.entered t).readReg64 .x0 = t.sp := by
      simpa (config := {decide := true}) only [Child.double, ite_false, BitVec.add_zero] using prepT.first
    have second : (Child.double.entered t).readReg64 .x1 = t.sp + 288#64 := by
      simpa (config := {decide := true}) only [Child.double, ite_true] using prepT.second
    change Crypto.BlsG1Double.pointValue b.mem ((Child.double.entered t).readReg64 .x1) =
      Crypto.BlsG1Double.reference (Crypto.BlsG1Double.readPoint (Child.double.entered t).mem ((Child.double.entered t).readReg64 .x0)) at valueB
    rw [first,second,prepT.memory] at valueB
    exact valueB


theorem double_pair_round {base : Word} {s t : State}
    (pcS : s.pc = base+136#64) (pcT : t.pc = base+136#64) (stack : s.sp = t.sp)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : DoubleCode base s) (codeT : DoubleCode base t)
    (addS : AddCode base s) (addT : AddCode base t)
    (workS : Workspace s) (workT : Workspace t)
    (alignedS : ((Child.double.entered s).readReg64 .lr).toNat % 4 = 0)
    (alignedT : ((Child.double.entered t).readReg64 .lr).toNat % 4 = 0)
    (canonicalS : ∀ i, Crypto.BlsG1Double.inputValue
      (Crypto.BlsG1Double.Standard.ARM64.layout (Child.double.entered s))
      (Child.double.entered s).mem i < Crypto.BlsFpNeg.modulus)
    (canonicalT : ∀ i, Crypto.BlsG1Double.inputValue
      (Crypto.BlsG1Double.Standard.ARM64.layout (Child.double.entered t))
      (Child.double.entered t).mem i < Crypto.BlsFpNeg.modulus) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = 3 + BlsG1Double.Standard.ARM64.stepsBound ∧
      DoubleOutcome base s a ∧ DoubleOutcome base t b := by
  have prepS := Child.prepared .double pcS
  have prepT := Child.prepared .double pcT
  obtain ⟨a,b,events,pathA,pathB,count,valA,valB,retA,retB,frameA,frameB⟩ :=
    double_ready_pair pcS pcT stack loadedS loadedT liveS liveT
      (double_code_same prepS.stack prepS.memory codeS) (double_code_same prepT.stack prepT.memory codeT)
      (work_same prepS.stack prepS.memory workS) (work_same prepT.stack prepT.memory workT)
      alignedS alignedT canonicalS canonicalT
  have finish {u v : State} {ev : List Crypto.ARM64.Imported.InstructionObservation}
      (pc : u.pc = base+136#64) (work : Workspace u) (code : DoubleCode base u) (add : AddCode base u)
      (path : LinkedExecution base u ev v)
      (value : Crypto.BlsG1Double.pointValue v.mem (u.sp+288#64) =
        Crypto.BlsG1Double.reference (Crypto.BlsG1Double.readPoint u.mem u.sp))
      (returned : Crypto.BlsG1Double.ARM64.ReturnFacts (Child.double.entered u) v)
      (frame : ∀ p, ¬(doubleScope base (Child.double.entered u)).exclusive p → v.mem.cells p = u.mem.cells p) :
      DoubleOutcome base u v := by
    have prep := Child.prepared .double pc
    have sp : v.sp = u.sp := returned.stack.trans prep.stack
    have outside (p : Word) (away : ¬(activeStack u).Contains p) : v.mem.cells p = u.mem.cells p :=
      frame p (fun hit => away (double_held prep work.valid hit))
    exact ⟨value,returned,work.after path sp,double_code_after path sp outside code,
      add_code_after path sp outside add,outside⟩
  exact ⟨a,b,events,pathA,pathB,count,finish pcS workS codeS addS pathA valA retA frameA,
    finish pcT workT codeT addT pathB valB retB frameB⟩

#print axioms double_pair_round

#print axioms double_ready_pair
end Crypto.BlsG1Mul.ARM64.Standard
