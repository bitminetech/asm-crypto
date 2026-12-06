import Proofs.SHA512Block.ARM64CompressionInput
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame preservesRegisters)

private theorem run_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s <;> simp_all [runDecoded]

set_option maxRecDepth 8192 in
private theorem unpack_keeps (s : Arm64.State) (n : Nat) : RegisterFrame nativeSaved s (loadInputRun s n) := by
  induction n with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    exact ih.trans ((decoded_register_frame _ loadWordCode _ (by decide +kernel)).trans
      (decoded_register_frame _ loadWordLatch _ (by decide +kernel)))

private theorem schedule_keeps (s : Arm64.State) (n : Nat) :
    RegisterFrame nativeSaved s (extendScheduleRun n s) := by
  induction n generalizing s with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    exact (decoded_register_frame _ scheduleIteration s (by decide +kernel)).trans (ih _)

private theorem eight_keeps (s : Arm64.State) (n : Nat) (fit : n ≤ 8) :
    RegisterFrame nativeSaved s (eightRoundRun s n) := by
  induction n with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    have each : ∀ i : Fin 8, (groupRound i.val).all (preservesRegisters nativeSaved) = true := by
      decide +kernel
    exact (ih (by omega)).trans (decoded_register_frame _ (groupRound n) _ (each ⟨n, by omega⟩))

private theorem groups_keep (s : Arm64.State) (n : Nat) : RegisterFrame nativeSaved s (runGroups s n) := by
  induction n with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    apply ih.trans
    change RegisterFrame nativeSaved (runGroups s n) (runRoundGroup (runGroups s n))
    unfold runRoundGroup
    exact (eight_keeps _ 8 (by decide)).trans (decoded_register_frame _ _ _ (by decide +kernel))

private theorem feed_keeps (s : Arm64.State) (n : Nat) (fit : n ≤ 4) :
    RegisterFrame nativeSaved s (feedRun s n) := by
  induction n with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    have each : ∀ i : Fin 4, (feedPair i.val).all (preservesRegisters nativeSaved) = true := by
      decide +kernel
    exact (ih (by omega)).trans (decoded_register_frame _ (feedPair n) _ (each ⟨n, by omega⟩))

theorem compressor_keeps (s : Arm64.State) : RegisterFrame nativeSaved s (compressorDigest s) := by
  have load : RegisterFrame nativeSaved s (scheduleEntry s) :=
    (unpack_keeps s 16).trans (decoded_register_frame _ scheduleCount _ (by decide +kernel))
  have schedule : RegisterFrame nativeSaved s (expandedSchedule s) :=
    load.trans (schedule_keeps _ 64)
  have round : RegisterFrame nativeSaved s (roundsEntry s) :=
    schedule.trans (decoded_register_frame _ roundSetup _ (by decide +kernel))
  exact round.trans ((groups_keep _ 10).trans (feed_keeps _ 4 (by decide)))

end Crypto.SHA512Block.ARM64
