import Proofs.Ed25519PublicKey.ARM64PowerRoundBindings

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Reference.SHA512Block (Word)

private def keep19 (r : Nat) : Bool := r == 19

private theorem branchDestination (s : Arm64.State) (disp : Word) :
    (linkedBranch s disp).readReg64 .x19 = s.readReg64 .x19 := rfl

private theorem squareDestination (s : Arm64.State) : (squareEntry s).readReg64 .x19 = s.readReg64 .x19 :=
  (branchDestination (squareSite s) _).trans
    ((decoded_register_frame keep19 powerSquareArgs s (by decide +kernel)).regs 19 (by decide))

private theorem productDestination (s : Arm64.State) :
    (productEntry s).readReg64 .x19 = (powerChosen (squared s)).readReg64 .x19 :=
  (branchDestination (productSite s) _).trans
    ((decoded_register_frame keep19 powerProductArgs (powerChosen (squared s)) (by decide +kernel)).regs 19 (by decide))

private theorem probeDestination (s : Arm64.State) : (powerChosen s).readReg64 .x19 = s.readReg64 .x19 := by
  have load : (powerLoaded s).readReg64 .x19 = s.readReg64 .x19 :=
    (decoded_register_frame keep19 powerProbeLoad s (by decide +kernel)).regs 19 (by decide)
  have shift : (powerShifted s).readReg64 .x19 = (powerLoaded s).readReg64 .x19 := by
    rw [powerShifted, Crypto.X25519.Invert.ARM64.shift_effect]
    rfl
  have branch : (powerChosen s).readReg64 .x19 = (powerShifted s).readReg64 .x19 := by
    rw [powerChosen, Crypto.X25519.Invert.ARM64.skip_effect]
    split <;> rfl
  exact branch.trans (shift.trans load)

attribute [local irreducible] squareEntry squared productEntry multiplied powerChosen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerRound_destination {base s i} (ready : PowerRoundPlacement base s i) :
    (powerRound base s).readReg64 .x19 = s.readReg64 .x19 := by
  have square : (squared s).readReg64 .x19 = s.readReg64 .x19 := by
    unfold squared
    exact ((field_result .mul _ ready.square).keeps.regs 19 (by decide : nativeSaved 19 = true)).trans
      (squareDestination s)
  have probe := (probeDestination (squared s)).trans square
  have pick : (powerRoundSelected base s).readReg64 .x19 = s.readReg64 .x19 := by
    unfold powerRoundSelected
    split
    · next taken =>
      unfold multiplied
      exact ((field_result .mul _ (ready.product taken).field).keeps.regs 19 (by decide : nativeSaved 19 = true)).trans
        ((productDestination s).trans probe)
    · exact probe
  unfold powerRound
  exact ((decoded_register_frame keep19 powerLatch _ (by decide +kernel)).regs 19 (by decide)).trans pick

theorem powerEntered_destination (s : Arm64.State) :
    (powerEntered s).readReg64 .x19 = s.readReg64 .x2 := by
  let start := powerSaved s
  let move : List Arm64.Instr := [.logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0]
  let rest := powerSetup.drop 1
  have setup : powerSetup = move ++ rest := rfl
  have x2 : start.readReg64 .x2 = s.readReg64 .x2 :=
    (decoded_register_frame (· == 2) powerSave s (by decide +kernel)).regs 2 (by decide)
  have copied (t : Arm64.State) : (runDecoded move t).readReg64 .x19 = t.readReg64 .x2 := by
    simp (config := {decide := true}) [move, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
  have fixed : (runDecoded rest (runDecoded move start)).readReg64 .x19 = (runDecoded move start).readReg64 .x19 :=
    (decoded_register_frame keep19 rest _ (by decide +kernel)).regs 19 (by decide)
  unfold powerEntered
  rw [setup, run_append]
  exact fixed.trans ((copied start).trans x2)

attribute [local irreducible] powerPrefix powerEntered

set_option maxRecDepth 8192 in
theorem powerPrefix_destination {base s} (path : PowerPlacement base s)
    (n : Nat) (fits : n ≤ 255) : (powerPrefix base s n).readReg64 .x19 = s.readReg64 .x2 := by
  induction n with
  | zero => rw [powerPrefix]; exact powerEntered_destination s
  | succ n ih =>
    rw [powerPrefix]
    exact (powerRound_destination (path.rounds ⟨n, by omega⟩)).trans (ih (by omega))

end Crypto.Ed25519.PublicKey.ARM64
