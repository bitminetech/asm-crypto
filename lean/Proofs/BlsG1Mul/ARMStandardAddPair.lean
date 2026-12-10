import Proofs.BlsG1Mul.ARMStandardChildTrace
import Proofs.BlsG1Mul.ARMStandardPostDouble
import Proofs.BlsG1Mul.ARMStandardAddRound

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Mul.ARM64 (view)

theorem add_ready_pair {base : Word} {s t : State}
    (pcS : s.pc = base+292#64) (pcT : t.pc = base+292#64) (stack : s.sp = t.sp) (output : s.readReg64 .x19 = t.readReg64 .x19)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : AddCode base (Child.add.entered s)) (codeT : AddCode base (Child.add.entered t))
    (workS : Workspace (Child.add.entered s)) (workT : Workspace (Child.add.entered t))
    (alignedS : ((Child.add.entered s).readReg64 .lr).toNat % 4 = 0)
    (alignedT : ((Child.add.entered t).readReg64 .lr).toNat % 4 = 0)
    (canonicalS : ∀ second i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.ARM64.layout (Child.add.entered s))
      (Child.add.entered s).mem second i < Crypto.BlsFpNeg.modulus)
    (canonicalT : ∀ second i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.ARM64.layout (Child.add.entered t))
      (Child.add.entered t).mem second i < Crypto.BlsFpNeg.modulus) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = 4 + BlsG1Add.Standard.ARM64.stepsBound ∧
      Crypto.BlsG1Double.pointValue a.mem s.sp =
        Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint s.mem (s.sp+288#64))
          (Crypto.BlsG1Double.readPoint s.mem (s.sp+144#64)) ∧
      Crypto.BlsG1Double.pointValue b.mem t.sp =
        Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint t.mem (t.sp+288#64))
          (Crypto.BlsG1Double.readPoint t.mem (t.sp+144#64)) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.add.entered s) a ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.add.entered t) b ∧
      (∀ p, ¬(addScope base (Child.add.entered s)).exclusive p → a.mem.cells p = s.mem.cells p) ∧
      (∀ p, ¬(addScope base (Child.add.entered t)).exclusive p → b.mem.cells p = t.mem.cells p) := by
  have prepS := Child.prepared .add pcS
  have prepT := Child.prepared .add pcT
  let x := addInvocation prepS (prepS.live.trans liveS) alignedS codeS workS canonicalS
  let y := addInvocation prepT (prepT.live.trans liveT) alignedT codeT workT canonicalT
  have seenX : x.cpu = view (addScope base (Child.add.entered s)) (Child.add.entered s) := rfl
  have seenY : y.cpu = view (addScope base (Child.add.entered t)) (Child.add.entered t) := rfl
  obtain ⟨a,b,smallA,smallB,events,pathA,pathB,viewA,viewB,resultA,resultB,count,frameA,frameB⟩ :=
    add_paired_calls .add (Or.inl rfl) pcS pcT stack output loadedS loadedT liveS liveT x y seenX seenY
  have valueA := add_actual_value (Child.add.entered s) a smallA x seenX viewA resultA
  have valueB := add_actual_value (Child.add.entered t) b smallB y seenY viewB resultB
  have retA := Crypto.BlsG1Mul.ARM64.restore_child_return (addScope base (Child.add.entered s)) (Child.add.entered s) a x.cpu smallA seenX viewA resultA.caller
  have retB := Crypto.BlsG1Mul.ARM64.restore_child_return (addScope base (Child.add.entered t)) (Child.add.entered t) b y.cpu smallB seenY viewB resultB.caller
  refine ⟨a,b,events,pathA,pathB,count,?_,?_,retA,retB,frameA,frameB⟩
  · simpa only [Crypto.BlsG1Add.ARM64.layout, Crypto.BlsG1Add.Standard.ARM64.firstPoint,
      Crypto.BlsG1Add.Standard.ARM64.secondPoint, prepS.first, prepS.second, prepS.result (by decide), prepS.memory,
      Child.add, ite_true, ite_false] using valueA
  · simpa only [Crypto.BlsG1Add.ARM64.layout, Crypto.BlsG1Add.Standard.ARM64.firstPoint,
      Crypto.BlsG1Add.Standard.ARM64.secondPoint, prepT.first, prepT.second, prepT.result (by decide), prepT.memory,
      Child.add, ite_true, ite_false] using valueB

structure AddOutcome (base : Word) (s out : State) : Prop where
  value : Crypto.BlsG1Double.pointValue out.mem s.sp =
    Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint s.mem (s.sp+288#64))
      (Crypto.BlsG1Double.readPoint s.mem (s.sp+144#64))
  returned : Crypto.BlsG1Double.ARM64.ReturnFacts (Child.add.entered s) out
  work : Workspace out
  doubleCode : DoubleCode base out
  addCode : AddCode base out
  frame : ∀ p, ¬(activeStack s).Contains p → out.mem.cells p = s.mem.cells p

theorem add_pair_round {base : Word} {s t : State}
    (pcS : s.pc = base+292#64) (pcT : t.pc = base+292#64) (stack : s.sp = t.sp) (output : s.readReg64 .x19 = t.readReg64 .x19)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : DoubleCode base s) (codeT : DoubleCode base t)
    (addS : AddCode base s) (addT : AddCode base t)
    (workS : Workspace s) (workT : Workspace t)
    (alignedS : ((Child.add.entered s).readReg64 .lr).toNat % 4 = 0)
    (alignedT : ((Child.add.entered t).readReg64 .lr).toNat % 4 = 0)
    (canonicalS : ∀ second i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.ARM64.layout (Child.add.entered s))
      (Child.add.entered s).mem second i < Crypto.BlsFpNeg.modulus)
    (canonicalT : ∀ second i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.ARM64.layout (Child.add.entered t))
      (Child.add.entered t).mem second i < Crypto.BlsFpNeg.modulus) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = 4 + BlsG1Add.Standard.ARM64.stepsBound ∧
      AddOutcome base s a ∧ AddOutcome base t b := by
  have prepS := Child.prepared .add pcS
  have prepT := Child.prepared .add pcT
  obtain ⟨a,b,events,pathA,pathB,count,valA,valB,retA,retB,frameA,frameB⟩ :=
    add_ready_pair pcS pcT stack output loadedS loadedT liveS liveT
      (add_code_same prepS.stack prepS.memory addS) (add_code_same prepT.stack prepT.memory addT)
      (work_same prepS.stack prepS.memory workS) (work_same prepT.stack prepT.memory workT)
      alignedS alignedT canonicalS canonicalT
  have finish {u v : State} {ev : List Crypto.ARM64.Imported.InstructionObservation}
      (pc : u.pc = base+292#64) (work : Workspace u) (code : DoubleCode base u) (add : AddCode base u)
      (path : LinkedExecution base u ev v)
      (value : Crypto.BlsG1Double.pointValue v.mem u.sp =
        Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint u.mem (u.sp+288#64))
          (Crypto.BlsG1Double.readPoint u.mem (u.sp+144#64)))
      (returned : Crypto.BlsG1Double.ARM64.ReturnFacts (Child.add.entered u) v)
      (frame : ∀ p, ¬(addScope base (Child.add.entered u)).exclusive p → v.mem.cells p = u.mem.cells p) :
      AddOutcome base u v := by
    have prep := Child.prepared .add pc
    have sp : v.sp = u.sp := returned.stack.trans prep.stack
    have outside (p : Word) (away : ¬(activeStack u).Contains p) : v.mem.cells p = u.mem.cells p :=
      frame p (fun hit => away (add_held prep work.valid hit))
    exact ⟨value,returned,work.after path sp,double_code_after path sp outside code,
      add_code_after path sp outside add,outside⟩
  exact ⟨a,b,events,pathA,pathB,count,finish pcS workS codeS addS pathA valA retA frameA,
    finish pcT workT codeT addT pathB valB retB frameB⟩

#print axioms add_pair_round


#print axioms add_ready_pair
end Crypto.BlsG1Mul.ARM64.Standard
