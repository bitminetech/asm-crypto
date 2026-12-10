import Proofs.BlsG1Mul.ARMStandardDoublePair
import Proofs.BlsG1Mul.ARMStandardAddPair
import Proofs.BlsG1Mul.ARMStandardGroupSteps

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open EthLib.Cryptography.Bls (Fp G1)

theorem double_group_pair {base : Word} {s t : State} {p q : G1 Fp}
    (pcS : s.pc = base+136#64) (pcT : t.pc = base+136#64) (stack : s.sp = t.sp)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : DoubleCode base s) (codeT : DoubleCode base t)
    (addS : AddCode base s) (addT : AddCode base t) (workS : Workspace s) (workT : Workspace t)
    (pointS : pointValue s.mem s.sp = coordinates p) (pointT : pointValue t.mem t.sp = coordinates q) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = 3 + BlsG1Double.Standard.ARM64.stepsBound ∧
      DoubleOutcome base s a ∧ DoubleOutcome base t b ∧
      pointValue a.mem (s.sp+288#64) = coordinates p.double ∧ pointValue b.mem (t.sp+288#64) = coordinates q.double := by
  have prepS := Child.prepared .double pcS
  have prepT := Child.prepared .double pcT
  obtain ⟨a,b,events,pathA,pathB,count,resA,resB⟩ := double_pair_round pcS pcT stack loadedS loadedT liveS liveT
    codeS codeT addS addT workS workT (aligned_child_link .double loadedS prepS)
    (aligned_child_link .double loadedT prepT) (child_double_input prepS pointS) (child_double_input prepT pointT)
  refine ⟨a,b,events,pathA,pathB,count,resA,resB,?_,?_⟩
  · simpa only [Crypto.BlsG1Double.reference, (Crypto.BlsG1Mul.decoded_point pointS).2] using resA.value
  · simpa only [Crypto.BlsG1Double.reference, (Crypto.BlsG1Mul.decoded_point pointT).2] using resB.value

theorem add_group_pair {base : Word} {s t : State} {p q r u : G1 Fp}
    (pcS : s.pc = base+292#64) (pcT : t.pc = base+292#64) (stack : s.sp = t.sp)
    (output : s.readReg64 .x19 = t.readReg64 .x19)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : DoubleCode base s) (codeT : DoubleCode base t)
    (addS : AddCode base s) (addT : AddCode base t) (workS : Workspace s) (workT : Workspace t)
    (leftS : pointValue s.mem (s.sp+288#64) = coordinates p) (rightS : pointValue s.mem (s.sp+144#64) = coordinates q)
    (leftT : pointValue t.mem (t.sp+288#64) = coordinates r) (rightT : pointValue t.mem (t.sp+144#64) = coordinates u) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = 4 + BlsG1Add.Standard.ARM64.stepsBound ∧
      AddOutcome base s a ∧ AddOutcome base t b ∧
      pointValue a.mem s.sp = coordinates (p.add q) ∧ pointValue b.mem t.sp = coordinates (r.add u) := by
  have prepS := Child.prepared .add pcS
  have prepT := Child.prepared .add pcT
  obtain ⟨a,b,events,pathA,pathB,count,resA,resB⟩ := add_pair_round pcS pcT stack output loadedS loadedT liveS liveT
    codeS codeT addS addT workS workT (aligned_child_link .add loadedS prepS)
    (aligned_child_link .add loadedT prepT) (child_add_inputs prepS leftS rightS) (child_add_inputs prepT leftT rightT)
  refine ⟨a,b,events,pathA,pathB,count,resA,resB,?_,?_⟩
  · simpa only [Crypto.BlsG1Add.reference, (Crypto.BlsG1Mul.decoded_point leftS).2,
      (Crypto.BlsG1Mul.decoded_point rightS).2] using resA.value
  · simpa only [Crypto.BlsG1Add.reference, (Crypto.BlsG1Mul.decoded_point leftT).2,
      (Crypto.BlsG1Mul.decoded_point rightT).2] using resB.value

#print axioms double_group_pair
#print axioms add_group_pair
end Crypto.BlsG1Mul.ARM64.Standard
