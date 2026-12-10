import Proofs.BlsG1Mul.ARMStandardCalls
import Proofs.ARM64.ImportedFetchBinding

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported

theorem aligned_child_link {base : Word} {s t : State} (child : Child)
    (loaded : (program base).CodeLoaded s.mem)
    (entry : Prepared child base s t) : (t.readReg64 .lr).toNat % 4 = 0 := by
  have aligned : base.toNat % 4 = 0 := (codeLoaded_iff.mp loaded).1
  rw [entry.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,aligned]
  cases child <;> decide +kernel

#print axioms aligned_child_link
end Crypto.BlsG1Mul.ARM64.Standard
