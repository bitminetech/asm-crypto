import Proofs.SHA512OneShot.ARM64BlockLoopResult
import Proofs.SHA512Block.ARM64CompressionRegisters

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame preservesRegisters)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512Block.RISCV64 (wordOffset)

private def tracked (r : Nat) : Bool := r == 1

private theorem schedule_keeps (s : Arm64.State) (n : Nat) :
    RegisterFrame tracked s (extendScheduleRun n s) := by
  induction n generalizing s with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    exact (decoded_register_frame _ scheduleIteration s (by decide +kernel)).trans (ih _)

private theorem eight_keeps (s : Arm64.State) (n : Nat) (fit : n ≤ 8) :
    RegisterFrame tracked s (eightRoundRun s n) := by
  induction n with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    have each : ∀ i : Fin 8, (groupRound i.val).all (preservesRegisters tracked) = true := by
      decide +kernel
    exact (ih (by omega)).trans (decoded_register_frame _ (groupRound n) _ (each ⟨n, by omega⟩))

private theorem groups_keep (s : Arm64.State) (n : Nat) : RegisterFrame tracked s (runGroups s n) := by
  induction n with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    apply ih.trans
    change RegisterFrame tracked (runGroups s n) (runRoundGroup (runGroups s n))
    unfold runRoundGroup
    exact (eight_keeps _ 8 (by decide)).trans (decoded_register_frame _ _ _ (by decide +kernel))

private theorem feed_keeps (s : Arm64.State) (n : Nat) (fit : n ≤ 4) :
    RegisterFrame tracked s (feedRun s n) := by
  induction n with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    have each : ∀ i : Fin 4, (feedPair i.val).all (preservesRegisters tracked) = true := by
      decide +kernel
    exact (ih (by omega)).trans (decoded_register_frame _ (feedPair n) _ (each ⟨n, by omega⟩))

set_option maxRecDepth 8192 in
theorem body_advances_input (s : Arm64.State) (ready : CompressionInput s) :
    (compressorDigest s).readReg64 .x1 = s.readReg64 .x1 + 128#64 := by
  have load := (loadInputRun_effect s ready.input 16 (by decide)).source
  have count : RegisterFrame tracked (loadInputRun s 16) (scheduleEntry s) :=
    decoded_register_frame _ scheduleCount _ (by decide +kernel)
  have extend := schedule_keeps (scheduleEntry s) 64
  have start : RegisterFrame tracked (expandedSchedule s) (roundsEntry s) :=
    decoded_register_frame _ roundSetup _ (by decide +kernel)
  have rounds := groups_keep (roundsEntry s) 10
  have feed := feed_keeps (runGroups (roundsEntry s) 10) 4 (by decide)
  have kept : RegisterFrame tracked (loadInputRun s 16) (compressorDigest s) :=
    (((count.trans extend).trans start).trans rounds).trans feed
  exact (kept.regs 1 (by decide)).trans load

end Crypto.SHA512OneShot.ARM64
