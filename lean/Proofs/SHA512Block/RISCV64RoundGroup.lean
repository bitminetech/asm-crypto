import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64RoundRenaming

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk execute_append)
open Crypto.Reference.SHA512Block (State round)

def rotateOnce (r : Reg) : Reg :=
  if r = 8 then 23 else if r = 9 then 8 else if r = 18 then 9 else
  if r = 19 then 18 else if r = 20 then 19 else if r = 21 then 20 else
  if r = 22 then 21 else if r = 23 then 22 else r

private def rotateBack (r : Reg) : Reg :=
  if r = 8 then 9 else if r = 9 then 18 else if r = 18 then 19 else
  if r = 19 then 20 else if r = 20 then 21 else if r = 21 then 22 else
  if r = 22 then 23 else if r = 23 then 8 else r

private theorem rotateOnce_injective : Function.Injective rotateOnce := by
  have inv (r : Reg) : rotateBack (rotateOnce r) = r := by
    unfold rotateBack rotateOnce
    revert r; decide +kernel
  exact Function.LeftInverse.injective inv

def rotateRoles : Nat → Reg → Reg
  | 0, r => r
  | k + 1, r => rotateRoles k (rotateOnce r)

private theorem rotateRoles_injective (k : Nat) : Function.Injective (rotateRoles k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k h => exact h.comp rotateOnce_injective

private theorem rotateRoles_zero (k : Nat) : rotateRoles k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k h => exact h

theorem rotateRoles_constant (k : Nat) : rotateRoles k 24 = 24 := by
  induction k with
  | zero => rfl
  | succ k h => exact h

theorem rotateRoles_message (k : Nat) : rotateRoles k 25 = 25 := by
  induction k with
  | zero => rfl
  | succ k h => exact h

def roleRotation (k : Nat) : RegisterRenaming :=
  ⟨rotateRoles k, rotateRoles_injective k, rotateRoles_zero k⟩

theorem roleRotation_next (k : Nat) (s : CPU) :
    rotatedState (workingStateWith (roleRotation k) s) =
      workingStateWith (roleRotation (k + 1)) s := rfl

def roundOps (k : Nat) : List Op := firstRound.map (rename (rotateRoles k))

def roundGroupImage : List (Array UInt8) :=
  (Crypto.SHA512Blocks.Image.RISCV64.drop 72).take (8 * 40)

def roundImage (k : Nat) : List (Array UInt8) :=
  (Crypto.SHA512Blocks.Image.RISCV64.drop (72 + 40 * k)).take 40

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem group_rounds_decode (k : Fin 8) :
    (roundImage k.val).mapM decodeChunk = some (roundOps k.val) := by
  fin_cases k <;> decide +kernel

theorem round_state (k : Nat) (s : CPU) :
    workingStateWith (roleRotation (k + 1)) (execute (roundOps k) s) =
      round (currentMessage s) (currentConstant s) (workingStateWith (roleRotation k) s) := by
  have result := renamedRound_state (roleRotation k) s
  dsimp only at result
  rw [roleRotation_next] at result
  simpa only [roleRotation, rotateRoles_constant, rotateRoles_message, roundOps,
    currentMessage, currentConstant] using result

end Crypto.SHA512Block.RISCV64
