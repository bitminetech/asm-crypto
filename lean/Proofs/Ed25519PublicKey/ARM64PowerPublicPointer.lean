import Proofs.Ed25519PublicKey.ARM64PowerRoundBindings

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)

private theorem keepsExponent (u : Arm64.State) (d : Word) :
    (linkedBranch u d).readReg64 .x21 = u.readReg64 .x21 := rfl

theorem square_keepsExponent {base s i} (p : PowerRoundPlacement base s i) :
    (squared s).readReg64 .x21 = s.readReg64 .x21 := by
  have prep : (squareSite s).readReg64 .x21 = s.readReg64 .x21 :=
    (decoded_register_frame (· == 21) powerSquareArgs s (by decide +kernel)).regs 21 (by decide)
  have entry : (squareEntry s).readReg64 .x21 = (squareSite s).readReg64 .x21 := keepsExponent _ _
  have body : (squared s).readReg64 .x21 = (squareEntry s).readReg64 .x21 :=
    (field_result .mul (squareEntry s) p.square).keeps.regs 21 (by decide : nativeSaved 21 = true)
  exact body.trans (entry.trans prep)

private theorem probed_keepsExponent (s : Arm64.State) :
    (powerChosen s).readReg64 .x21 = s.readReg64 .x21 := by
  have loaded : (powerLoaded s).readReg64 .x21 = s.readReg64 .x21 :=
    (decoded_register_frame (· == 21) powerProbeLoad s (by decide +kernel)).regs 21 (by decide)
  have shifted : (powerShifted s).readReg64 .x21 = (powerLoaded s).readReg64 .x21 := by
    rw [powerShifted, Crypto.X25519.Invert.ARM64.shift_effect]
    rfl
  have branch : (powerChosen s).readReg64 .x21 = (powerShifted s).readReg64 .x21 := by
    rw [powerChosen, Crypto.X25519.Invert.ARM64.skip_effect]
    split <;> rfl
  exact branch.trans (shifted.trans loaded)

private theorem product_keepsExponent {base s i} (p : PowerRoundPlacement base s i)
    (takes : (powerChosen (squared s)).pc = base + 104#64) :
    (multiplied s).readReg64 .x21 = (powerChosen (squared s)).readReg64 .x21 := by
  let call := powerChosen (squared s)
  have prep : (productSite s).readReg64 .x21 = call.readReg64 .x21 :=
    (decoded_register_frame (· == 21) powerProductArgs call (by decide +kernel)).regs 21 (by decide)
  have entry : (productEntry s).readReg64 .x21 = (productSite s).readReg64 .x21 := keepsExponent _ _
  have body : (multiplied s).readReg64 .x21 = (productEntry s).readReg64 .x21 :=
    (field_result .mul (productEntry s) (p.product takes).field).keeps.regs 21
      (by decide : nativeSaved 21 = true)
  exact body.trans (entry.trans prep)

private theorem latch_keepsExponent (s : Arm64.State) :
    (runDecoded powerLatch s).readReg64 .x21 = s.readReg64 .x21 := by
  unfold powerLatch
  simp only [runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm]
  repeat' split
  all_goals rfl

attribute [local irreducible] powerPrefix powerRoundSelected

theorem round_keepsExponent {base s i} (p : PowerRoundPlacement base s i) :
    (powerRound base s).readReg64 .x21 = s.readReg64 .x21 := by
  have readyPtr := (probed_keepsExponent (squared s)).trans (square_keepsExponent p)
  have tail : (powerRoundSelected base s).readReg64 .x21 = s.readReg64 .x21 := by
    unfold powerRoundSelected
    split
    · next yes => exact (product_keepsExponent p yes).trans readyPtr
    · exact readyPtr
  exact (latch_keepsExponent _).trans tail

theorem powerPrefix_keepsExponent {base s} (p : PowerPlacement base s) :
    ∀ n ≤ 255, (powerPrefix base s n).readReg64 .x21 = (powerEntered s).readReg64 .x21 := by
  intro n fit
  induction n with
  | zero => rw [powerPrefix]
  | succ n ih =>
    rw [powerPrefix]
    exact (round_keepsExponent (p.rounds ⟨n, by omega⟩)).trans (ih (by omega))

end Crypto.Ed25519.PublicKey.ARM64
