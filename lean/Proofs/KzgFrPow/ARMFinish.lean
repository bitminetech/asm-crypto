import Proofs.KzgFrPow.ARMRoundState
import Proofs.KzgFrPow.ARMReturn

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (restoreCode savedRegister)
open Crypto.Kzg.FrInverse.ARM64 (copyPair four_effect)
open Crypto.P256.ModAdd.ARM64 (WriteBlock ReadBlock readLimbs writeLimbs)
open Crypto.Poly1305.ARM64 (run_append fragment_replay checkStraightLine_permitted)

def copiedResult (s : State) : State := runDecoded (copyPair ++ copyPair) (resultPointers s)

structure OutputArea (s : State) : Prop where
  fromValid : Region.Valid ⟨s.sp, 32⟩
  toValid : Region.Valid ⟨s.readReg64 .x19, 32⟩
  apart : Region.Disjoint ⟨s.sp, 32⟩ ⟨s.readReg64 .x19, 32⟩
  write : WriteBlock s.mem (s.readReg64 .x19)

theorem output_copy {base : Word} {s : State} {e : ExponentWords}
    (resources : RoundState base e s) (permission : OutputArea s) :
    (copiedResult s).mem = writeLimbs s.mem (s.readReg64 .x19) (readLimbs s.mem s.sp) ∧
      (copiedResult s).sp = s.sp ∧ (copiedResult s).status = s.status := by
  have source : (resultPointers s).readReg64 .x11 = s.sp := rfl
  have target : (resultPointers s).readReg64 .x12 = s.readReg64 .x19 := rfl
  have mem : (resultPointers s).mem = s.mem := rfl
  have reads : ReadBlock s.mem s.sp := by
    simpa only [slot, activeScratch, Crypto.HMACSHA256.regionSlice,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using resources.memory.readable 0 (by decide)
  obtain ⟨wrote, sp, _, live, _, _⟩ := four_effect (resultPointers s)
    (by rw [source]; exact permission.fromValid) (by rw [target]; exact permission.toValid)
    (by rw [source, target]; exact permission.apart)
    (by rw [source, mem]; exact reads)
    (by rw [target, mem]; exact permission.write)
  refine ⟨?_, sp, live⟩
  change (runDecoded (copyPair ++ copyPair) (resultPointers s)).mem = _
  rw [wrote, source, target, mem]

def finishedPower (s : State) : State := runDecoded finish s

theorem finish_path_effect {base : Word} {entry s : State} {e : ExponentWords}
    (resources : RoundState base e s) (atReturn : s.pc = base + 0xc8#64)
    (can : OutputArea s) (saved : Restoration entry (released (copiedResult s))) :
    (∃ events, LinkedExecution (imageAt base) s events (finishedPower s)) ∧
      (finishedPower s).mem = writeLimbs s.mem (s.readReg64 .x19) (readLimbs s.mem s.sp) ∧
      (finishedPower s).sp = entry.sp ∧ (finishedPower s).pc = entry.readReg64 .lr ∧
      (finishedPower s).status = .Running ∧ (finishedPower s).readReg64 .x0 = 0#64 ∧
      ∀ i : Fin 12, (finishedPower s).readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val) := by
  have suffix : finishedPower s = runDecoded (restoreCode 96#64) (released (copiedResult s)) := by
    unfold finishedPower
    rw [power_return_split, run_append, run_append, run_append, result_cursors_effect]
    change runDecoded _ (runDecoded releaseLocals (copiedResult s)) = _
    rw [release_effect]
    rfl
  obtain ⟨ret, stack, mem, running, success, regs⟩ := restore_effect saved
  obtain ⟨copy, _, live⟩ := output_copy resources can
  have done : (finishedPower s).status = .Running := by
    rw [suffix, running]
    exact live.trans resources.live
  obtain ⟨events, run⟩ := fragment_replay finish_fetched atReturn resources.code done
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.power) run
    (checkStraightLine_permitted finish_fetched)
  refine ⟨⟨events, linked⟩, ?_, suffix.symm ▸ stack, suffix.symm ▸ ret, done, ?_, fun i => suffix.symm ▸ regs i⟩
  · rw [suffix, mem]
    exact copy
  · rw [suffix, success]
    rfl

end Crypto.Kzg.FrPow.ARM64
