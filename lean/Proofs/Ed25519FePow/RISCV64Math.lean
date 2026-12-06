import Proofs.Ed25519FePow.RISCV64Branch
import Proofs.Ed25519PublicKey.RISCV64PowerRound

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Invert (ProductChain)
open Crypto.Ed25519.PublicKey.RISCV64 (PowerRoundGeometry powerLoop powerSquared powerBase powerProbeResult
  powerAccumulator powerIteration_products)
open EthLib.Base.ByteOrder (ofLE)

structure RoundInputs (s : CPU) (base : FieldElement) (e : Nat) where
  initial : ofLE (powerAccumulator s) = 1
  round : ∀ n < 255, PowerRoundGeometry (powerLoop s n)
  index : ∀ n < 255, (powerSquared (powerLoop s n)).reg 9#5 = BitVec.ofNat 64 (254 - n)
  constant : ∀ n < 255,
    let t := powerSquared (powerLoop s n)
    t.mem.read64 (t.reg 18#5 + BitVec.ofNat 64 (8 * ((254 - n) / 64))) = exponentWord e ((254 - n) / 64)
  baseRead : ∀ n < 255, powerBase (powerProbeResult (powerLoop s n)) = base

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem loop_reference (s : CPU) (base : FieldElement) (e : Nat) (ready : RoundInputs s base e) (n : Nat)
    (bound : n ≤ 255) : ProductChain base n (exponentPrefix e n) (powerAccumulator (powerLoop s n)) := by
  induction n with
  | zero => exact .initial ready.initial
  | succ n ih =>
    let mid := powerLoop s n
    let sq := powerSquared mid
    have old := ih (by omega)
    rw [exponentPrefix_parent e n (by omega)] at old
    have actual := powerIteration_products mid (ready.round n (by omega))
    have bit : Crypto.Ed25519.PublicKey.RISCV64.exponentBit sq = decide (exponentPrefix e (n + 1) % 2 = 1) :=
      (exponent_value sq ⟨254 - n, by omega⟩ e (ready.index n (by omega)) (ready.constant n (by omega))).trans
        (exponentPrefix_bit e n)
    by_cases one : exponentPrefix e (n + 1) % 2 = 1
    · have selected := actual.odd (bit.trans (by simp [one]))
      rw [ready.baseRead n (by omega)] at selected
      exact .squareMultiply old one selected.1 selected.2
    · have selected := actual.even (bit.trans (by simp [one]))
      exact .square old (by omega) selected

theorem full_result (s : CPU) (base publicExponent : FieldElement) (fits : ofLE publicExponent < 2 ^ 255)
    (ready : RoundInputs s base (ofLE publicExponent)) :
    RepresentsPower base publicExponent (powerAccumulator (powerLoop s 255)) := by
  have result := loop_reference s base (ofLE publicExponent) ready 255 (by decide)
  rw [(short_prefixes _).1] at result
  exact chain_matches fits result

end Crypto.Ed25519.FePow.RISCV64
