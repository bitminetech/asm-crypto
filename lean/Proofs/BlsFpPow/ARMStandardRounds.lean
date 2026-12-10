import Proofs.BlsFpPow.ARMStandardRound
import Proofs.BlsFpPow.ARMSerial

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Linked (LinkedExecution)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem run_rounds {base : Word} (c : Invocation base) (s : State) (a : Fp) (left n : Nat)
    (fits : left ≤ 96) (entry : RoundEntry c s a left n)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧
      RoundEntry c out a 0 ((digitsFromHigh c.exponentWords.value left).foldl appendDigit n) := by
  induction left generalizing s n with
  | zero => exact ⟨s, [], .nil _ entry.live, entry⟩
  | succ left ih =>
    obtain ⟨mid, early, first, known⟩ := execute_round c entry (by omega) fits wrapper product
    rw [Nat.succ_sub_one] at known
    obtain ⟨out, late, rest, closed⟩ := ih mid _ (by omega) known (first.keeps_code wrapper) (first.keeps_code product)
    exact ⟨out, early ++ late, first.append rest, closed⟩

end Crypto.BlsFpPow.ARM64.Standard
