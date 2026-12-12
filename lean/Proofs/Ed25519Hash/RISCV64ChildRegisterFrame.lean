import Proofs.SHA512Update.RISCV64PublicTiming
import Proofs.SHA512Final.RISCV64Equal
import Proofs.SHA512Blocks.RISCV64SeedPlatform

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute callerEnter callerLeave execute_keeps_register)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.SHA512Blocks.RISCV64 (returned_platformRegisters)
open Crypto.AES128CTR.RISCV64 (run_keeps_register)

def PlatformRegister (r : Reg) : Prop := r = 3#5 ∨ r = 4#5

theorem static_register (code : List Op) (s : CPU) (r : Reg) (reserved : PlatformRegister r)
    (gp : code.all (fun i => !(i.target == some 3#5)) = true)
    (tp : code.all (fun i => !(i.target == some 4#5)) = true) :
    (execute code s).reg r = s.reg r := by
  rcases reserved with rfl | rfl
  · exact execute_keeps_register code s _ gp
  · exact execute_keeps_register code s _ tp

local macro "platformStep " p:term : tactic =>
  `(tactic| refine (static_register _ _ _ $p (by decide +kernel) (by decide +kernel)).trans ?_)

namespace Update

open Crypto.SHA512Update.RISCV64

private theorem described_platform (s : CPU) (r : Reg) (h : PlatformRegister r) :
    ((Crypto.SHA512Update.RISCV64.described s)).reg r = s.reg r := by
  unfold Crypto.SHA512Update.RISCV64.described Crypto.SHA512Update.RISCV64.opened
  platformStep h
  platformStep h
  rfl

private theorem gate_platform (s : CPU) (r : Reg) (h : PlatformRegister r) :
    (afterGate s).reg r = s.reg r := by
  unfold afterGate
  platformStep h
  exact described_platform _ _ h

private theorem tail_platform (s : CPU) (n : Nat) (r : Reg) (h : PlatformRegister r) :
    (tailReturned s n).reg r = s.reg r := by
  unfold tailReturned tailStatus tailEnd tailStart seedCopyAfterGuard
  platformStep h
  platformStep h
  rw [show ∀ t : CPU, seedCopyGuard.step t = execute [seedCopyGuard] t from fun _ => rfl]
  platformStep h
  refine (copyPlatform _ _ r h).trans ?_
  platformStep h
  rfl

theorem freshShort (s : CPU) (k : Nat) (r : Reg) (h : PlatformRegister r) :
    (tailReturned (afterGate s) k).reg r = s.reg r :=
  (tail_platform _ _ _ h).trans (gate_platform _ _ h)

private theorem direct_platform (s : CPU) (r : Reg) (h : PlatformRegister r) :
    (directTarget s).reg r = s.reg r := by
  unfold directTarget directEntry directPrepared
  platformStep h
  platformStep h
  rfl

theorem freshDirect (s : CPU) (k : Nat) (r : Reg) (h : PlatformRegister r) :
    (tailReturned (freshEnd s) k).reg r = s.reg r := by
  refine (tail_platform _ _ _ h).trans ?_
  unfold freshEnd freshCore
  rw [returned_platformRegisters _ _ _ h]
  exact (direct_platform _ _ h).trans (gate_platform _ _ h)

private theorem refill_platform (s : CPU) (r : Reg) (h : PlatformRegister r) :
    (afterRefill s).reg r = s.reg r := by
  unfold afterRefill refillRouted refillCopyDone refillCopyStart seedCopyAfterGuard
  platformStep h
  rw [show ∀ t : CPU, seedCopyGuard.step t = execute [seedCopyGuard] t from fun _ => rfl]
  platformStep h
  refine (copyPlatform _ _ r h).trans ?_
  platformStep h
  unfold refillSelected
  split
  · platformStep h
    platformStep h
    exact described_platform _ _ h
  · platformStep h
    exact described_platform _ _ h

theorem partialRefill (s : CPU) (r : Reg) (h : PlatformRegister r) :
    (finish (afterRefill s)).reg r = s.reg r := by
  unfold finish returnReady
  platformStep h
  platformStep h
  exact refill_platform _ _ h

private theorem filled_platform (s : CPU) (r : Reg) (h : PlatformRegister r) :
    (filledStage s).reg r = s.reg r := by
  unfold filledStage
  platformStep h
  rw [returned_platformRegisters _ _ _ h]
  unfold refillCore BufferSite.enter
  platformStep h
  platformStep h
  exact refill_platform _ _ h

private theorem progressed_platform (s : CPU) (r : Reg) (h : PlatformRegister r) :
    (progressedGate s).reg r = s.reg r := by
  unfold progressedGate
  platformStep h
  exact filled_platform _ _ h

theorem aligned (s : CPU) (k : Nat) (r : Reg) (h : PlatformRegister r) :
    (tailReturned (alignedEnd s) k).reg r = s.reg r := by
  refine (tail_platform _ _ _ h).trans ?_
  unfold alignedEnd
  split
  · exact progressed_platform _ _ h
  · rw [returned_platformRegisters _ _ _ h]
    unfold progressedCore
    exact (direct_platform _ _ h).trans (progressed_platform _ _ h)

private theorem copy_unaligned (s : CPU) (n : Nat) (r : Reg) (h : PlatformRegister r) :
    (unalignedPrefix s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unalignedPrefix]
    platformStep h
    exact ih

private theorem slow_platform (s : CPU) (n : Nat) (r : Reg) (h : PlatformRegister r) :
    (slowRounds s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [slowRounds]
    unfold slowNext slowReturned
    platformStep h
    rw [returned_platformRegisters _ _ _ h]
    unfold slowEntered BufferSite.enter slowPrepared slowCopied slowStarted slowGated
    platformStep h
    platformStep h
    platformStep h
    refine (copy_unaligned _ _ _ h).trans ?_
    platformStep h
    platformStep h
    exact ih

theorem unaligned (s : CPU) (k : Nat) (r : Reg) (h : PlatformRegister r) :
    (tailReturned (unalignedEnd s) k).reg r = s.reg r := by
  refine (tail_platform _ _ _ h).trans ?_
  unfold unalignedEnd slowExit
  platformStep h
  exact (slow_platform _ _ _ h).trans (filled_platform _ _ h)

end Update

namespace Final

open Crypto.SHA512OneShot.RISCV64 (clearPrefix)

private theorem cleared_platform (s : CPU) (n : Nat) (r : Reg) (h : PlatformRegister r) :
    (clearPrefix s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clearPrefix]
    platformStep h
    exact ih

private theorem select_platform (s : CPU) (n : Nat) (r : Reg) (h : PlatformRegister r) :
    (selected s n).reg r = s.reg r := by
  unfold selected paddedState
  platformStep h
  rw [← padGuard_state]
  platformStep h
  refine (padPlatform _ _ _ h).trans ?_
  platformStep h
  rfl

private theorem length_platform (s : CPU) (n : Nat) (r : Reg) (h : PlatformRegister r) :
    (lengthSite s n).reg r = s.reg r := by
  unfold lengthSite
  split
  · exact select_platform _ _ _ h
  · unfold extraCleared clearStart extraReturned
    refine (cleared_platform _ _ _ h).trans ?_
    platformStep h
    rw [returned_platformRegisters _ _ _ h]
    unfold extraEntry extraBuffers
    platformStep h
    platformStep h
    exact select_platform _ _ _ h

theorem done_platform (s : CPU) (input : Input) (r : Reg) (h : PlatformRegister r) :
    (Crypto.SHA512Final.RISCV64.done s input).reg r = s.reg r := by
  unfold Crypto.SHA512Final.RISCV64.done Crypto.SHA512Final.RISCV64.statusSite
    Crypto.SHA512Final.RISCV64.lengthReady emitted emitFinal lastReturned lastEntry lastBuffers
  platformStep h
  platformStep h
  refine (digestPlatform _ _ _ h).trans ?_
  platformStep h
  rw [returned_platformRegisters _ _ _ h]
  platformStep h
  platformStep h
  unfold sealedLength endianStart encodeDone encodeStart
  refine (lengthReversePlatform _ _ _ h).trans ?_
  platformStep h
  refine (lengthStorePlatform _ _ _ h).trans ?_
  rw [← lengthSetupCore_effect]
  platformStep h
  refine (length_platform _ _ _ h).trans ?_
  unfold seedFinalizeEntered
  platformStep h
  rfl

end Final
end Crypto.Ed25519.Hash.RISCV64
