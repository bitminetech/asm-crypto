import Proofs.KzgFrInverse.ARMBody
import Proofs.KzgFrInverse.ARMReturn

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (restoreCode savedRegister)
open Crypto.P256.ModAdd.ARM64 (WriteBlock readLimbs writeLimbs)
open Crypto.Poly1305.ARM64 (run_append fragment_replay checkStraightLine_permitted)

def copiedResult (s : State) : State := runDecoded (copyPair ++ copyPair) (resultPointers s)

structure OutputArea (s : State) : Prop where
  fromValid : Region.Valid ⟨s.sp, 32⟩
  toValid : Region.Valid ⟨s.readReg64 .x19, 32⟩
  apart : Region.Disjoint ⟨s.sp, 32⟩ ⟨s.readReg64 .x19, 32⟩
  write : WriteBlock s.mem (s.readReg64 .x19)

theorem output_copy {base : Word} {s : State} {e : ExponentWords} (resources : RoundResources base s e) (permission : OutputArea s) :
    (copiedResult s).mem = writeLimbs s.mem (s.readReg64 .x19) (readLimbs s.mem s.sp) ∧
      (copiedResult s).sp = s.sp ∧ (copiedResult s).status = s.status := by
  have source : (resultPointers s).readReg64 .x11 = s.sp := rfl
  have target : (resultPointers s).readReg64 .x12 = s.readReg64 .x19 := rfl
  have mem : (resultPointers s).mem = s.mem := rfl
  obtain ⟨wrote, sp, _, live, _, _⟩ := four_effect (resultPointers s)
    (by rw [source]; exact permission.fromValid) (by rw [target]; exact permission.toValid)
    (by rw [source, target]; exact permission.apart)
    (by rw [source, mem]; exact resources.productMemory.leftRead)
    (by rw [target, mem]; exact permission.write)
  refine ⟨?_, sp, live⟩
  change (runDecoded (copyPair ++ copyPair) (resultPointers s)).mem = _
  rw [wrote, source, target, mem]

def finishedPower (s : State) : State := runDecoded powerReturn s

theorem return_path_effect {base : Word} {entry s : State} {e : ExponentWords} {value : Nat}
    (leave : BodyResult base entry s e value)
    (can : OutputArea s) (saved : Restoration entry (released (copiedResult s))) :
    (∃ events, LinkedExecution (imageAt base) s events (finishedPower s)) ∧
      (finishedPower s).mem = writeLimbs s.mem (entry.readReg64 .x0) (readLimbs s.mem s.sp) ∧
      (finishedPower s).sp = entry.sp ∧ (finishedPower s).pc = entry.readReg64 .lr ∧
      (finishedPower s).status = .Running ∧
      ∀ i : Fin 12, (finishedPower s).readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val) := by
  have suffix : finishedPower s = runDecoded (restoreCode 96#64) (released (copiedResult s)) := by
    unfold finishedPower
    rw [power_return_split, run_append, run_append, run_append, result_cursors_effect]
    change runDecoded _ (runDecoded releaseLocals (copiedResult s)) = _
    rw [release_effect]
    rfl
  obtain ⟨ret, stack, mem, running, regs⟩ := restore_effect saved
  obtain ⟨copy, _, live⟩ := output_copy leave.returnGrants can
  have done : (finishedPower s).status = .Running := by
    rw [suffix, running]
    exact live.trans leave.returnGrants.live
  obtain ⟨events, run⟩ := fragment_replay power_exit_fetched leave.exitPC leave.returnGrants.powerCode done
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.power) run
    (checkStraightLine_permitted power_exit_fetched)
  refine ⟨⟨events, linked⟩, ?_, ?_, ?_, done, ?_⟩
  · rw [suffix, mem]
    change (copiedResult s).mem = _
    rw [copy, leave.destination]
  · rw [suffix]
    exact stack
  · rw [suffix]
    exact ret
  · rw [suffix]
    exact regs

end Crypto.Kzg.FrInverse.ARM64
