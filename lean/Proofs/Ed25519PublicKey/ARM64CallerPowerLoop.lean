import Proofs.Ed25519PublicKey.ARM64CallerPowerRound
import Proofs.Ed25519PublicKey.ARM64PowerDestination

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Word)

structure CallerPowerPrefix (root base table : Word) (entry : Arm64.State) (n : Nat) : Prop where
  path : LinkedPath (powerEntered entry) (powerPrefix base entry n)
  pc : (powerPrefix base entry n).pc = base + (if n = 255 then 128#64 else 72#64)
  live : (powerPrefix base entry n).status = .Running
  stack : (powerPrefix base entry n).sp = root - 640#64
  exponentPtr : (powerPrefix base entry n).readReg64 .x21 = table
  destination : (powerPrefix base entry n).readReg64 .x19 = entry.readReg64 .x0
  counter : (powerPrefix base entry n).readReg64 .x20 = (if n = 255 then -1#64 else BitVec.ofNat 64 (254 - n))

private theorem transportPowerCaller {root base table entry n} {scope : BorrowScope}
    (initial : PowerLoopCaller root base table (powerEntered entry)) (current : CallerPowerPrefix root base table entry n)
    (fits : n < 255) (permissions : ScopedPermissions scope (powerEntered entry).mem)
    (outside : ∀ j : Fin 32, ¬scope.exclusive (table + BitVec.ofNat 64 j.val)) :
    PowerLoopCaller root base table (powerPrefix base entry n) := by
  have pc := current.pc
  rw [if_neg (by omega : n ≠ 255)] at pc
  exact ⟨pc, current.live, current.stack, initial.stackFits, initial.stackAligned, initial.text.transport current.path,
    current.exponentPtr, initial.exponent.transport permissions outside current.path, initial.rights.transport current.path⟩

private theorem nextPhase (n : Fin 255) :
    (if 254 - n.val = 0 then 128#64 else 72#64) = (if n.val + 1 = 255 then 128#64 else 72#64) := by
  have last : 254 - n.val = 0 ↔ n.val + 1 = 255 := by have := n.isLt; omega
  by_cases done : n.val + 1 = 255
  · rw [if_pos done, if_pos (last.mpr done)]
  · rw [if_neg done, if_neg (fun h => done (last.mp h))]

private theorem nextIndex : ∀ n : Fin 255, BitVec.ofNat 64 (254 - n.val) - 1#64 =
    (if n.val + 1 = 255 then -1#64 else BitVec.ofNat 64 (254 - (n.val + 1))) := by decide +kernel

private theorem powerPrefix_next (base : Word) (entry : Arm64.State) (n : Nat) :
    powerPrefix base entry (n + 1) = powerRound base (powerPrefix base entry n) := rfl

private theorem advancePowerPrefix {root base table entry n} (current : CallerPowerPrefix root base table entry n)
    (fits : n < 255) (next : PowerCallerStep root base table (powerPrefix base entry n) ⟨254 - n, by omega⟩) :
    CallerPowerPrefix root base table entry (n + 1) := by
  have advance := powerPrefix_next base entry n
  constructor
  · rw [advance]
    exact current.path.trans next.path
  · rw [advance]
    exact next.pc.trans (congrArg (fun off : Word => base + off) (nextPhase ⟨n, fits⟩))
  · rw [advance]
    exact next.placement.awake
  · rw [advance]
    exact next.stack
  · rw [advance]
    exact next.exponentPtr
  · rw [advance]
    exact (powerRound_destination next.placement).trans current.destination
  · rw [advance]
    exact next.counter.trans (nextIndex ⟨n, fits⟩)

private theorem powerPrefix_permissions {s t : Arm64.State} {scope : BorrowScope} (path : LinkedPath s t)
    (initial : ScopedPermissions scope s.mem) : ScopedPermissions scope t.mem := by
  obtain ⟨_, ran⟩ := path
  exact initial.transport ran.keepsPermissions

set_option maxRecDepth 8192 in
theorem powerPrefix_fromEntry {root base table entry} {scope : BorrowScope}
    (initial : PowerLoopCaller root base table (powerEntered entry))
    (index : (powerEntered entry).readReg64 .x20 = 254#64) (permissions : ScopedPermissions scope (powerEntered entry).mem)
    (outside : ∀ j : Fin 32, ¬scope.exclusive (table + BitVec.ofNat 64 j.val)) :
    ∀ n ≤ 255, CallerPowerPrefix root base table entry n := by
  intro n bound
  induction n with
  | zero =>
    exact ⟨⟨[], .nil _ initial.live⟩, initial.pc, initial.live, initial.stack, initial.exponentPtr,
      powerEntered_destination entry, index⟩
  | succ n ih =>
    have fits : n < 255 := by omega
    have prior := ih (by omega)
    have count := prior.counter
    rw [if_neg (by omega : n ≠ 255)] at count
    have call := transportPowerCaller initial prior fits permissions outside
    exact advancePowerPrefix prior fits
      (callerPower_round call (powerPrefix_permissions prior.path permissions) outside ⟨254 - n, by omega⟩ count)

theorem powerRoundPlacements_fromEntry {root base table entry} {scope : BorrowScope}
    (initial : PowerLoopCaller root base table (powerEntered entry))
    (index : (powerEntered entry).readReg64 .x20 = 254#64) (permissions : ScopedPermissions scope (powerEntered entry).mem)
    (outside : ∀ j : Fin 32, ¬scope.exclusive (table + BitVec.ofNat 64 j.val)) :
    ∀ i : Fin 255, PowerRoundPlacement base (powerPrefix base entry i.val) (exponentRound i) := by
  intro i
  have prior := powerPrefix_fromEntry initial index permissions outside i.val (Nat.le_of_lt i.isLt)
  have call := transportPowerCaller initial prior i.isLt permissions outside
  have count := prior.counter
  rw [if_neg (by have := i.isLt; omega : i.val ≠ 255)] at count
  exact (callerPower_round call (powerPrefix_permissions prior.path permissions) outside (exponentRound i) count).placement

end Crypto.Ed25519.PublicKey.ARM64
