import Proofs.Ed25519PublicKey.ARM64PowerRoundTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)

private theorem powerPrefix_init (base : Word) (s : Arm64.State) :
    powerPrefix base s 0 = powerEntered s := rfl

private theorem powerPrefix_next (base : Word) (s : Arm64.State) (n : Nat) :
    powerPrefix base s (n + 1) = powerRound base (powerPrefix base s n) := rfl

attribute [local irreducible] powerPrefix powerRound

set_option maxRecDepth 8192 in
theorem powerLoop_linkedTracePublic_count {base s t} (left : PowerPlacement base s) (right : PowerPlacement base t)
    (stack : (powerEntered s).sp = (powerEntered t).sp)
    (pointer : (powerEntered s).readReg64 .x21 = (powerEntered t).readReg64 .x21) :
    ∀ n ≤ 255, ∃ e, LinkedReplay (powerEntered s) e (powerPrefix base s n) ∧
      LinkedReplay (powerEntered t) e (powerPrefix base t n) ∧ e.length ≤ n * 8256 := by
  intro n bound
  induction n with
  | zero =>
    rw [powerPrefix_init, powerPrefix_init]
    exact ⟨[], .nil _ left.enterLive, .nil _ right.enterLive, Nat.le_refl 0⟩
  | succ n ih =>
    let j : Fin 255 := ⟨n, by omega⟩
    have sameSp := (powerPrefix_stack left n (by omega)).trans
      (stack.trans (powerPrefix_stack right n (by omega)).symm)
    have samePtr := (powerPrefix_keepsExponent left n (by omega)).trans
      (pointer.trans (powerPrefix_keepsExponent right n (by omega)).symm)
    obtain ⟨before, a, b, earlier⟩ := ih (by omega)
    obtain ⟨after, x, y, later⟩ := powerRound_linkedTracePublic_count (left.rounds j) (right.rounds j) sameSp samePtr
    rw [powerPrefix_next, powerPrefix_next]
    exact ⟨before ++ after, a.append x, b.append y, by rw [List.length_append]; omega⟩

theorem powerLoop_linkedTracePublic {base s t} (left : PowerPlacement base s) (right : PowerPlacement base t)
    (stack : (powerEntered s).sp = (powerEntered t).sp)
    (pointer : (powerEntered s).readReg64 .x21 = (powerEntered t).readReg64 .x21) :
    ∀ n ≤ 255, ∃ e, LinkedReplay (powerEntered s) e (powerPrefix base s n) ∧
      LinkedReplay (powerEntered t) e (powerPrefix base t n) := by
  intro n bound
  obtain ⟨e, a', b', _⟩ := powerLoop_linkedTracePublic_count left right stack pointer n bound
  exact ⟨e, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
