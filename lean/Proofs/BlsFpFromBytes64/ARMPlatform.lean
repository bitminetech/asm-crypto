import Proofs.BlsFpFromBytes64.ARMTail

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

def platform (r : Nat) : Bool := r == 18

private theorem args_platform (i : Stage) (s : State) : RegisterFrame platform s (stateArgs i s) :=
  decoded_register_frame _ _ _ (by cases i <;> decide +kernel)

private theorem branch_platform (s : State) (d : Word) :
    RegisterFrame platform s (Crypto.ChaCha20.ARM64.execute (.bl d) s) := by
  rw [call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r held
  have reg : r = 18#5 := by
    apply BitVec.eq_of_toNat_eq
    exact beq_iff_eq.mp held
  subst r
  rfl

private theorem entered_platform (i : Stage) (s : State) : RegisterFrame platform s (entered i s) :=
  (args_platform i s).trans (branch_platform _ _)

theorem completed_platform (s : State) : RegisterFrame platform s (completed s) := by
  have a : RegisterFrame platform s (captured s) :=
    decoded_register_frame _ _ _ (by decide +kernel)
  have b : RegisterFrame platform (captured s) (initialized s) :=
    decoded_register_frame _ _ _ (by decide +kernel)
  have leafMul (i : MulSite) (curr : State) : RegisterFrame platform curr (mulResultState i curr) :=
    (entered_platform i.stage curr).trans (decoded_register_frame platform BlsFpMul.ARM64.stagedCode _
      (by decide +kernel))
  have c : RegisterFrame platform (afterHigh s) (afterSum s) :=
    (entered_platform .sum _).trans (decoded_register_frame platform BlsFpAdd.ARM64.Standard.fullCode _
      (by decide +kernel))
  have d : RegisterFrame platform (afterSum s) (completed s) :=
    decoded_register_frame _ _ _ (by decide +kernel)
  exact ((((a.trans b).trans (leafMul .low _)).trans (leafMul .high _)).trans c).trans d

end Crypto.BlsFpFromBytes64.ARM64
