import Proofs.BlsFpPow.ARMStandardRoundPublic
import Proofs.BlsFpPow.ARMStandardRounds

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Linked (LinkedExecution)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem rounds_paired {base : Word} {c d : Invocation base} {s t : State} {a b : Fp} (left n : Nat) (fits : left ≤ 96)
    (first : RoundEntry c s a left n) (second : RoundEntry d t b left n)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) (address : (exponentArea c.cpu).base = (exponentArea d.cpu).base)
    (exponent : c.exponentWords.value = d.exponentWords.value) :
    let result := (digitsFromHigh c.exponentWords.value left).foldl appendDigit n
    ∃ outS outT events, events.length ≤ 2319 * left ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      RoundEntry c outS a 0 result ∧ RoundEntry d outT b 0 result := by
  induction left generalizing s t n with
  | zero => exact ⟨s, t, [], by decide, .nil _ first.live, .nil _ second.live, first, second⟩
  | succ left ih =>
    obtain ⟨u, v, early, count, one, two, nextS, nextT⟩ :=
      round_paired first second (by omega) fits codeS codeT mulS mulT stack address exponent
    rw [Nat.succ_sub_one] at nextS nextT
    rw [← exponent] at nextT
    obtain ⟨outS, outT, late, lateCount, three, four, finalS, finalT⟩ := ih _ (by omega) nextS nextT
      (one.keeps_code codeS) (two.keeps_code codeT) (one.keeps_code mulS) (two.keeps_code mulT)
    refine ⟨outS, outT, early ++ late, ?_, one.append three, two.append four, finalS, finalT⟩
    rw [List.length_append]
    omega

end Crypto.BlsFpPow.ARM64.Standard
