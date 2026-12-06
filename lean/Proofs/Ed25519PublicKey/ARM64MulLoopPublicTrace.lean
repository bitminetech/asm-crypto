import Proofs.Ed25519PublicKey.ARM64MulRoundPublicTrace

namespace Crypto.Ed25519.PublicKey.ARM64

private theorem mulPrefix_next (s : Arm64.State) (n : Nat) :
    mulPrefix s (n + 1) = mulRound (mulPrefix s n) := rfl

private theorem mulPrefix_start (s : Arm64.State) : mulPrefix s 0 = mulEntered s := rfl

attribute [local irreducible] mulPrefix mulRound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mulLoop_linkedTracePublic_count {base s t}
    (left : PointMulPlacement base s) (right : PointMulPlacement base t)
    (resS : ∀ i < 256, MulRoundResources (mulPrefix s i))
    (resT : ∀ i < 256, MulRoundResources (mulPrefix t i))
    (stack : (mulEntered s).sp = (mulEntered t).sp)
    (source : (mulEntered s).readReg64 .x20 = (mulEntered t).readReg64 .x20) :
    ∀ n ≤ 256,
      (mulPrefix s n).sp = (mulPrefix t n).sp ∧
        ∃ events, LinkedReplay (mulEntered s) events (mulPrefix s n) ∧
          LinkedReplay (mulEntered t) events (mulPrefix t n) ∧ events.length ≤ n * 262960 := by
  intro n bound
  induction n with
  | zero =>
    rw [mulPrefix_start, mulPrefix_start]
    exact ⟨stack, [], .nil _ left.entry.enteredLive, .nil _ right.entry.enteredLive, Nat.le_refl 0⟩
  | succ n ih =>
    have fit : n < 256 := by omega
    let i : Fin 256 := ⟨n, fit⟩
    let remain : Fin 256 := ⟨255 - n, by omega⟩
    let u := mulPrefix s n
    let v := mulPrefix t n
    have a := left.round i
    have b := right.round i
    have r := resS n fit
    have k := resT n fit
    obtain ⟨sp, prefixEvents, aPrefix, bPrefix, prefixCount⟩ := ih (by omega)
    have src := (mulPrefix_keepsScalar left resS n (by omega)).trans
      (source.trans (mulPrefix_keepsScalar right resT n (by omega)).symm)
    have countA : u.readReg64 .x21 = BitVec.ofNat 64 remain.val :=
      (mulAdded_keepsCounter a r).symm.trans (mulPrefix_counter left resS n fit)
    have countB : v.readReg64 .x21 = BitVec.ofNat 64 remain.val :=
      (mulAdded_keepsCounter b k).symm.trans (mulPrefix_counter right resT n fit)
    obtain ⟨tailEvents, aTail, bTail, tailCount⟩ := mulRound_linkedTracePublic_count a b r k remain sp src countA countB
    rw [mulPrefix_next, mulPrefix_next]
    have finalSp := (mulRound_keepsStack a r).trans (sp.trans (mulRound_keepsStack b k).symm)
    exact ⟨finalSp, prefixEvents ++ tailEvents, aPrefix.append aTail, bPrefix.append bTail, by rw [List.length_append]; omega⟩

theorem mulLoop_linkedTracePublic {base s t}
    (left : PointMulPlacement base s) (right : PointMulPlacement base t)
    (resS : ∀ i < 256, MulRoundResources (mulPrefix s i))
    (resT : ∀ i < 256, MulRoundResources (mulPrefix t i))
    (stack : (mulEntered s).sp = (mulEntered t).sp)
    (source : (mulEntered s).readReg64 .x20 = (mulEntered t).readReg64 .x20) :
    ∀ n ≤ 256,
      (mulPrefix s n).sp = (mulPrefix t n).sp ∧
        ∃ events, LinkedReplay (mulEntered s) events (mulPrefix s n) ∧
          LinkedReplay (mulEntered t) events (mulPrefix t n) := by
  intro n bound
  obtain ⟨sp, es, ps, pt, _⟩ := mulLoop_linkedTracePublic_count left right resS resT stack source n bound
  exact ⟨sp, es, ps, pt⟩

end Crypto.Ed25519.PublicKey.ARM64
