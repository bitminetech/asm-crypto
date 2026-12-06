import Proofs.Ed25519PublicKey.ARM64CallerMulRoundTail
import Proofs.Ed25519PublicKey.ARM64CallerPointStart

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)

structure CallerMulPrefix (root base : Word) (s : Arm64.State) (n : Nat) : Prop where
  path : LinkedPath (mulEntered s) (mulPrefix s n)
  pc : (mulPrefix s n).pc = base + (if n = 256 then 312#64 else 208#64)
  live : (mulPrefix s n).status = .Running
  stack : (mulPrefix s n).sp = root - 768#64
  scalar : (mulPrefix s n).readReg64 .x20 = (mulEntered s).readReg64 .x20
  destination : (mulPrefix s n).readReg64 .x19 = (mulEntered s).readReg64 .x19
  counter : (mulPrefix s n).readReg64 .x21 = (if n = 256 then -1#64 else BitVec.ofNat 64 (255 - n))

private theorem mulPrefixStateZero (s : Arm64.State) : mulPrefix s 0 = mulEntered s := rfl
private theorem mulPrefixStateNext (s : Arm64.State) (n : Nat) : mulPrefix s (n + 1) = mulRound (mulPrefix s n) := rfl

private theorem transportedRoundCaller {root base s n} (initial : MulRoundCaller root base (mulEntered s))
    (current : CallerMulPrefix root base s n) (fits : n < 256) : MulRoundCaller root base (mulPrefix s n) := by
  obtain ⟨_, ran⟩ := current.path
  have pc := current.pc
  rw [if_neg (by omega : n ≠ 256)] at pc
  refine ⟨pc, current.live, current.stack, initial.stackFits, initial.stackAligned,
    initial.rights.transport current.path, ran.keepsCode initial.mulText, initial.doubleText.transport current.path,
    initial.addText.transport current.path, ?_, ?_⟩
  · intro j
    exact ran.keepsReadable _ _ (initial.coefficient j)
  · intro j
    rw [current.scalar]
    exact ran.keepsReadable _ _ (initial.byteRights j)

private theorem phaseNext (n : Fin 256) :
    (if 255 - n.val = 0 then 312#64 else 208#64) = (if n.val + 1 = 256 then 312#64 else 208#64) := by
  have zero : 255 - n.val = 0 ↔ n.val + 1 = 256 := by have := n.isLt; omega
  by_cases last : n.val + 1 = 256
  · rw [if_pos last, if_pos (zero.mpr last)]
  · rw [if_neg last, if_neg (fun h => last (zero.mp h))]

private theorem counterNext : ∀ n : Fin 256,
    BitVec.ofNat 64 (255 - n.val) - 1#64 =
      (if n.val + 1 = 256 then -1#64 else BitVec.ofNat 64 (255 - (n.val + 1))) := by decide +kernel

private theorem advancePrefix {root base s n} (current : CallerMulPrefix root base s n) (fits : n < 256)
    (next : CallerMulIteration root base (mulPrefix s n) ⟨255 - n, by omega⟩) :
    CallerMulPrefix root base s (n + 1) := by
  have advance := mulPrefixStateNext s n
  constructor
  · rw [advance]
    exact current.path.trans next.path
  · rw [advance]
    exact next.nextPC.trans (congrArg (fun off : Word => base + off) (phaseNext ⟨n, fits⟩))
  · rw [advance]
    exact next.place.latchLive
  · rw [advance]
    exact next.nextStack
  · rw [advance]
    exact next.scalar.trans current.scalar
  · rw [advance]
    exact next.destination.trans current.destination
  · rw [advance]
    exact next.nextIndex.trans (counterNext ⟨n, fits⟩)

set_option maxRecDepth 8192 in
theorem mulPrefix_fromEntry {root base s} (initial : MulRoundCaller root base (mulEntered s))
    (index : (mulEntered s).readReg64 .x21 = 255#64) :
    ∀ n ≤ 256, CallerMulPrefix root base s n := by
  intro n bound
  induction n with
  | zero =>
    exact ⟨⟨[], .nil _ initial.live⟩, initial.entry, initial.live, initial.stack, rfl, rfl, index⟩
  | succ n ih =>
    have fits : n < 256 := by omega
    have current := ih (by omega)
    have count := current.counter
    rw [if_neg (by omega : n ≠ 256)] at count
    exact advancePrefix current fits (callerMulIteration (transportedRoundCaller initial current fits) ⟨255 - n, by omega⟩ count)

theorem mulRoundPlacements_fromEntry {root base s} (initial : MulRoundCaller root base (mulEntered s))
    (index : (mulEntered s).readReg64 .x21 = 255#64) (n : Fin 256) :
    CallerMulIteration root base (mulPrefix s n.val) ⟨255 - n.val, by have := n.isLt; omega⟩ := by
  have prefixResult := mulPrefix_fromEntry initial index n.val (Nat.le_of_lt n.isLt)
  have count := prefixResult.counter
  rw [if_neg (by have := n.isLt; omega : n.val ≠ 256)] at count
  exact callerMulIteration (transportedRoundCaller initial prefixResult n.isLt) _ count

end Crypto.Ed25519.PublicKey.ARM64
