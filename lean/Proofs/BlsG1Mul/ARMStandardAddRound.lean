import Proofs.BlsG1Mul.ARMStandardAddReady
import Proofs.BlsG1Mul.ARMStandardChildFrames
import Proofs.BlsG1Mul.ARMStandardResourcesSame
import Proofs.BlsG1Mul.ARMStandardWorkspacePreserve
import Proofs.BlsG1Mul.ARMStandardCodePreserve

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)

theorem add_round {base : Word} {s : State}
    (pc : s.pc = base + 292#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : DoubleCode base s) (addCode : AddCode base s)
    (work : Workspace s)
    (alignedReturn : ((Child.add.entered s).readReg64 .lr).toNat % 4 = 0)
    (canonical : ∀ second i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.ARM64.layout (Child.add.entered s))
      (Child.add.entered s).mem second i < Crypto.BlsFpNeg.modulus) :
    ∃ out events, LinkedExecution base s events out ∧
      Crypto.BlsG1Double.pointValue out.mem s.sp =
        Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint s.mem (s.sp+288#64))
          (Crypto.BlsG1Double.readPoint s.mem (s.sp+144#64)) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.add.entered s) out ∧
      Workspace out ∧ DoubleCode base out ∧ AddCode base out ∧
      ∀ p, ¬(activeStack s).Contains p → out.mem.cells p = s.mem.cells p := by
  let t := Child.add.entered s
  have prep : Prepared .add base s t := Child.prepared .add pc
  obtain ⟨out, events, path, value, returned, frame⟩ := add_ready pc loaded live
    (add_code_same prep.stack prep.memory addCode) (work_same prep.stack prep.memory work)
    alignedReturn canonical
  have stack : out.sp = s.sp := returned.stack.trans prep.stack
  have outside (p : Word) (away : ¬(activeStack s).Contains p) : out.mem.cells p = s.mem.cells p :=
    frame p (fun hit => away (add_held prep work.valid hit))
  exact ⟨out, events, path, value, returned, work.after path stack,
    double_code_after path stack outside code, add_code_after path stack outside addCode, outside⟩

#print axioms add_round
end Crypto.BlsG1Mul.ARM64.Standard
