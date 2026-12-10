import Proofs.BlsG1Mul.ARMStandardChildTrace
import Proofs.BlsG1Mul.ARMStandardFinishGroup

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Mul.ARM64 (view)

theorem finish_ready_pair {base : Word} {s t : State}
    (pcS : s.pc = base+404#64) (pcT : t.pc = base+404#64) (stack : s.sp = t.sp) (output : s.readReg64 .x19 = t.readReg64 .x19)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : AddCode base (Child.finish.entered s)) (codeT : AddCode base (Child.finish.entered t))
    (workS : Workspace (Child.finish.entered s)) (workT : Workspace (Child.finish.entered t))
    (alignedS : ((Child.finish.entered s).readReg64 .lr).toNat % 4 = 0)
    (alignedT : ((Child.finish.entered t).readReg64 .lr).toNat % 4 = 0)
    (outS : FinishOutput base (Child.finish.entered s)) (outT : FinishOutput base (Child.finish.entered t))
    (canonicalS : ∀ second i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.ARM64.layout (Child.finish.entered s))
      (Child.finish.entered s).mem second i < Crypto.BlsFpNeg.modulus)
    (canonicalT : ∀ second i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.ARM64.layout (Child.finish.entered t))
      (Child.finish.entered t).mem second i < Crypto.BlsFpNeg.modulus) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = 4 + BlsG1Add.Standard.ARM64.stepsBound ∧
      Crypto.BlsG1Double.pointValue a.mem (s.readReg64 .x19) =
        Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint s.mem s.sp)
          (Crypto.BlsG1Double.readPoint s.mem (s.sp+144#64)) ∧
      Crypto.BlsG1Double.pointValue b.mem (t.readReg64 .x19) =
        Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint t.mem t.sp)
          (Crypto.BlsG1Double.readPoint t.mem (t.sp+144#64)) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.finish.entered s) a ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.finish.entered t) b ∧
      (∀ p, ¬(addScope base (Child.finish.entered s)).exclusive p → a.mem.cells p = s.mem.cells p) ∧
      (∀ p, ¬(addScope base (Child.finish.entered t)).exclusive p → b.mem.cells p = t.mem.cells p) := by
  have prepS := Child.prepared .finish pcS
  have prepT := Child.prepared .finish pcT
  let x := finishInvocation prepS (prepS.live.trans liveS) alignedS codeS workS outS canonicalS
  let y := finishInvocation prepT (prepT.live.trans liveT) alignedT codeT workT outT canonicalT
  have seenX : x.cpu = view (addScope base (Child.finish.entered s)) (Child.finish.entered s) := rfl
  have seenY : y.cpu = view (addScope base (Child.finish.entered t)) (Child.finish.entered t) := rfl
  obtain ⟨a,b,smallA,smallB,events,pathA,pathB,viewA,viewB,resultA,resultB,count,frameA,frameB⟩ :=
    add_paired_calls .finish (Or.inr rfl) pcS pcT stack output loadedS loadedT liveS liveT x y seenX seenY
  have valueA := add_actual_value (Child.finish.entered s) a smallA x seenX viewA resultA
  have valueB := add_actual_value (Child.finish.entered t) b smallB y seenY viewB resultB
  have retA := Crypto.BlsG1Mul.ARM64.restore_child_return (addScope base (Child.finish.entered s)) (Child.finish.entered s) a x.cpu smallA seenX viewA resultA.caller
  have retB := Crypto.BlsG1Mul.ARM64.restore_child_return (addScope base (Child.finish.entered t)) (Child.finish.entered t) b y.cpu smallB seenY viewB resultB.caller
  refine ⟨a,b,events,pathA,pathB,count,?_,?_,retA,retB,frameA,frameB⟩

  · have first : (Child.finish.entered s).readReg64 .x0 = s.sp := by
      simpa (config := {decide := true}) only [ite_false, BitVec.add_zero] using prepS.first
    have second : (Child.finish.entered s).readReg64 .x1 = s.sp + 144#64 := by
      simpa (config := {decide := true}) using prepS.second
    have dest : (Child.finish.entered s).readReg64 .x2 = s.readReg64 .x19 := by
      simpa (config := {decide := true}) using prepS.result (by decide)
    change Crypto.BlsG1Double.pointValue a.mem ((Child.finish.entered s).readReg64 .x2) =
      Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint (Child.finish.entered s).mem ((Child.finish.entered s).readReg64 .x0))
        (Crypto.BlsG1Double.readPoint (Child.finish.entered s).mem ((Child.finish.entered s).readReg64 .x1)) at valueA
    rw [first,second,dest,prepS.memory] at valueA
    exact valueA
  · have first : (Child.finish.entered t).readReg64 .x0 = t.sp := by
      simpa (config := {decide := true}) only [ite_false, BitVec.add_zero] using prepT.first
    have second : (Child.finish.entered t).readReg64 .x1 = t.sp + 144#64 := by
      simpa (config := {decide := true}) using prepT.second
    have dest : (Child.finish.entered t).readReg64 .x2 = t.readReg64 .x19 := by
      simpa (config := {decide := true}) using prepT.result (by decide)
    change Crypto.BlsG1Double.pointValue b.mem ((Child.finish.entered t).readReg64 .x2) =
      Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint (Child.finish.entered t).mem ((Child.finish.entered t).readReg64 .x0))
        (Crypto.BlsG1Double.readPoint (Child.finish.entered t).mem ((Child.finish.entered t).readReg64 .x1)) at valueB
    rw [first,second,dest,prepT.memory] at valueB
    exact valueB




theorem finish_group_pair {base : Word} {s t : State} {p q r u : EthLib.Cryptography.Bls.G1 EthLib.Cryptography.Bls.Fp}
    (pcS : s.pc = base+404#64) (pcT : t.pc = base+404#64) (stack : s.sp = t.sp)
    (output : s.readReg64 .x19 = t.readReg64 .x19)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (addS : AddCode base s) (addT : AddCode base t) (workS : Workspace s) (workT : Workspace t)
    (outS : FinishOutput base (Child.finish.entered s)) (outT : FinishOutput base (Child.finish.entered t))
    (leftS : Crypto.BlsG1Double.pointValue s.mem s.sp = Crypto.BlsG1Double.coordinates p)
    (rightS : Crypto.BlsG1Double.pointValue s.mem (s.sp+144#64) = Crypto.BlsG1Double.coordinates q)
    (leftT : Crypto.BlsG1Double.pointValue t.mem t.sp = Crypto.BlsG1Double.coordinates r)
    (rightT : Crypto.BlsG1Double.pointValue t.mem (t.sp+144#64) = Crypto.BlsG1Double.coordinates u) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = 4 + BlsG1Add.Standard.ARM64.stepsBound ∧
      Crypto.BlsG1Double.pointValue a.mem (s.readReg64 .x19) = Crypto.BlsG1Double.coordinates (p.add q) ∧
      Crypto.BlsG1Double.pointValue b.mem (t.readReg64 .x19) = Crypto.BlsG1Double.coordinates (r.add u) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.finish.entered s) a ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.finish.entered t) b ∧
      (∀ v, ¬(addScope base (Child.finish.entered s)).exclusive v → a.mem.cells v = s.mem.cells v) ∧
      (∀ v, ¬(addScope base (Child.finish.entered t)).exclusive v → b.mem.cells v = t.mem.cells v) := by
  have prepS := Child.prepared .finish pcS
  have prepT := Child.prepared .finish pcT
  obtain ⟨a,b,events,pathA,pathB,count,valA,valB,retA,retB,frameA,frameB⟩ :=
    finish_ready_pair pcS pcT stack output loadedS loadedT liveS liveT
      (add_code_same prepS.stack prepS.memory addS) (add_code_same prepT.stack prepT.memory addT)
      (work_same prepS.stack prepS.memory workS) (work_same prepT.stack prepT.memory workT)
      (aligned_child_link .finish loadedS prepS) (aligned_child_link .finish loadedT prepT) outS outT
      (child_finish_inputs prepS leftS rightS) (child_finish_inputs prepT leftT rightT)
  refine ⟨a,b,events,pathA,pathB,count,?_,?_,retA,retB,frameA,frameB⟩
  · simpa only [Crypto.BlsG1Add.reference, (Crypto.BlsG1Mul.decoded_point leftS).2,
      (Crypto.BlsG1Mul.decoded_point rightS).2] using valA
  · simpa only [Crypto.BlsG1Add.reference, (Crypto.BlsG1Mul.decoded_point leftT).2,
      (Crypto.BlsG1Mul.decoded_point rightT).2] using valB

#print axioms finish_group_pair

#print axioms finish_ready_pair
end Crypto.BlsG1Mul.ARM64.Standard
