import Proofs.BlsFpSqrt.ARMStandardPowered
import Proofs.BlsFpPow.ARMStandardWholePublic
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFpPow.ARM64.Standard (FunctionalResult)

theorem realize_functional_power {base : Address} (c : Invocation base) {frontEvents events : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu frontEvents (poweredEntry c.cpu)) {out : State}
    (walk : LinkedExecution (Crypto.BlsFpPow.ARM64.Standard.imageAt (powAt base)) (powerInvocation c front).cpu events out)
    (facts : FunctionalResult (powerInvocation c front) out) :
    ∃ actual, LinkedExecution (imageAt base) (poweredEntry c.cpu) events actual ∧ Powered c actual := by
  have value := congrArg EthLib.Base.ByteOrder.ofLE facts.value
  unfold Crypto.BlsFpPow.ARM64.Standard.resultBytes Crypto.BlsFpPow.ARM64.Standard.inputBytes
    Crypto.BlsFpPow.ARM64.Standard.exponentBytes Crypto.BlsFpPow.reference at value
  simp only [Crypto.BlsFpPow.ARM64.Standard.decode_encoded] at value
  have saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) =
      (powerInvocation c front).cpu.readReg64 (savedRegister i.val) := by
    intro i
    fin_cases i
    · exact facts.abi.x18_to_x30 ⟨29, by decide⟩ (by decide)
    · exact facts.abi.x18_to_x30 ⟨30, by decide⟩ (by decide)
    · exact facts.abi.x18_to_x30 ⟨19, by decide⟩ (by decide)
    · exact facts.abi.x18_to_x30 ⟨20, by decide⟩ (by decide)
    · exact facts.abi.x18_to_x30 ⟨21, by decide⟩ (by decide)
    · exact facts.abi.x18_to_x30 ⟨22, by decide⟩ (by decide)
    · exact facts.abi.x18_to_x30 ⟨23, by decide⟩ (by decide)
    · exact facts.abi.x18_to_x30 ⟨24, by decide⟩ (by decide)
    · exact facts.abi.x18_to_x30 ⟨25, by decide⟩ (by decide)
    · exact facts.abi.x18_to_x30 ⟨26, by decide⟩ (by decide)
    · exact facts.abi.x18_to_x30 ⟨27, by decide⟩ (by decide)
    · exact facts.abi.x18_to_x30 ⟨28, by decide⟩ (by decide)
  apply realize_power c front walk _ facts.returns facts.abi.stack facts.active saved
  unfold Crypto.BlsFpPow.exponentValue at value
  rw [Crypto.BlsFpPow.ARM64.Standard.decode_encoded, EthLib.Base.ByteOrder.ofLE_toLE,
    Nat.mod_eq_of_lt (Nat.lt_trans (fromFp_canonical _) (by decide))] at value
  exact value
end Crypto.BlsFpSqrt.ARM64.Standard
