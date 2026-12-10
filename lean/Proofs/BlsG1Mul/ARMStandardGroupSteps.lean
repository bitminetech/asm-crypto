import Proofs.BlsG1Mul.ARMStandardDoubleRound
import Proofs.BlsG1Mul.ARMStandardAddRound
import Proofs.BlsG1Mul.ARMStandardCanonical
import Proofs.BlsG1Mul.ARMStandardAlignedLink
import Proofs.BlsG1Mul.Representation

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (coordinates pointValue)
open EthLib.Cryptography.Bls (Fp G1)

theorem double_group {base : Word} {s : State} {p : G1 Fp}
    (pc : s.pc = base + 136#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : DoubleCode base s) (addCode : AddCode base s)
    (work : Workspace s) (point : pointValue s.mem s.sp = coordinates p) :
    ∃ out events, LinkedExecution base s events out ∧ pointValue out.mem (s.sp+288#64) = coordinates p.double ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.double.entered s) out ∧
      Workspace out ∧ DoubleCode base out ∧ AddCode base out ∧
      ∀ a, ¬(activeStack s).Contains a → out.mem.cells a = s.mem.cells a := by
  have prep := Child.prepared .double pc
  obtain ⟨out, events, path, value, returned, working, doubling, adding, frame⟩ := double_round
    pc loaded live code addCode work (aligned_child_link .double loaded prep) (child_double_input prep point)
  refine ⟨out,events,path,?_,returned,working,doubling,adding,frame⟩
  simpa only [Crypto.BlsG1Double.reference, (Crypto.BlsG1Mul.decoded_point point).2] using value

theorem add_group {base : Word} {s : State} {p q : G1 Fp}
    (pc : s.pc = base + 292#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : DoubleCode base s) (addCode : AddCode base s)
    (work : Workspace s) (left : pointValue s.mem (s.sp+288#64) = coordinates p)
    (right : pointValue s.mem (s.sp+144#64) = coordinates q) :
    ∃ out events, LinkedExecution base s events out ∧ pointValue out.mem s.sp = coordinates (p.add q) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.add.entered s) out ∧
      Workspace out ∧ DoubleCode base out ∧ AddCode base out ∧
      ∀ a, ¬(activeStack s).Contains a → out.mem.cells a = s.mem.cells a := by
  have prep := Child.prepared .add pc
  obtain ⟨out, events, path, value, returned, working, doubling, adding, frame⟩ := add_round
    pc loaded live code addCode work (aligned_child_link .add loaded prep) (child_add_inputs prep left right)
  refine ⟨out,events,path,?_,returned,working,doubling,adding,frame⟩
  simpa only [Crypto.BlsG1Add.reference, (Crypto.BlsG1Mul.decoded_point left).2,
    (Crypto.BlsG1Mul.decoded_point right).2] using value

#print axioms double_group
#print axioms add_group
end Crypto.BlsG1Mul.ARM64.Standard
