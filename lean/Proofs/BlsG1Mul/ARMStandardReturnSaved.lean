import Proofs.BlsG1Mul.ARMStandardCallSaved
import Proofs.BlsG1Double.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.HMACSHA256.ARM64 (savedRegister)

theorem child_return_saved (c : Child) (s out : State)
    (returned : Crypto.BlsG1Double.ARM64.ReturnFacts (c.entered s) out) :
    out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
    out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 := by
  have before := c.saved s
  have a := returned.saved ⟨2,by decide⟩
  have b := returned.saved ⟨3,by decide⟩
  have c := returned.saved ⟨4,by decide⟩
  have d := returned.saved ⟨5,by decide⟩
  exact ⟨a.trans before.1, b.trans before.2.1, c.trans before.2.2.1, d.trans before.2.2.2⟩

#print axioms child_return_saved
end Crypto.BlsG1Mul.ARM64.Standard
