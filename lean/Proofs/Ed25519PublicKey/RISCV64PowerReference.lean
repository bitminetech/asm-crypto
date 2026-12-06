import Proofs.Ed25519PublicKey.RISCV64PowerRound
import Reference.X25519Invert

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Invert (ProductChain exponent exponentWord)
open EthLib.Base.ByteOrder (ofLE)

private theorem exponentIndex : ∀ i : Fin 255,
    ((BitVec.ofNat 64 i.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (i.val / 64)) ∧
      (BitVec.ofNat 64 i.val).toNat % 64 = i.val % 64 := by decide +kernel

theorem exponentBit_reference (s : CPU) (i : Fin 255) (index : s.reg 9#5 = BitVec.ofNat 64 i.val)
    (word : s.mem.read64 (s.reg 18#5 + BitVec.ofNat 64 (8 * (i.val / 64))) = exponentWord (i.val / 64)) :
    exponentBit s = exponent.testBit i.val := by
  unfold exponentBit
  dsimp only
  rw [index, (exponentIndex i).1, BitVec.add_comm (BitVec.ofNat 64 (8 * (i.val / 64))), word,
    (exponentIndex i).2, BitVec.getLsbD_ushiftRight, Nat.add_zero]
  exact Crypto.X25519.Invert.exponentBit i.val i.isLt

theorem exponentProbe_borrowedReference (s : CPU) (place : PowerProbePlacement s) (i : Fin 255)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem)
    (index : s.reg 9#5 = BitVec.ofNat 64 i.val)
    (word : s.mem.read64 (s.reg 18#5 + BitVec.ofNat 64 (8 * (i.val / 64))) = exponentWord (i.val / 64)) :
    BorrowedSailTrace scope.protected s (exponentProbeEvents s.pc (s.reg 9#5) (s.reg 18#5)) (exponentProbe s) ∧
      (exponentProbe s).pc = s.pc + (if exponent.testBit i.val then 24#64 else 34#64) := by
  refine ⟨exponentProbe_borrowedPublic s place rights, ?_⟩
  rw [(exponentProbe_effect s).pc, exponentBit_reference s i index word]

structure PowerReferenceInput (s : CPU) (base : FieldElement) where
  initial : ofLE (powerAccumulator s) = 1
  round : ∀ n < 255, PowerRoundGeometry (powerLoop s n)
  index : ∀ n < 255, (powerSquared (powerLoop s n)).reg 9#5 = BitVec.ofNat 64 (254 - n)
  constant : ∀ n < 255,
    let t := powerSquared (powerLoop s n)
    t.mem.read64 (t.reg 18#5 + BitVec.ofNat 64 (8 * ((254 - n) / 64))) = exponentWord ((254 - n) / 64)
  baseRead : ∀ n < 255, powerBase (powerProbeResult (powerLoop s n)) = base

def exponentPrefix (i : Nat) : Nat := exponent / 2 ^ (255 - i)

private theorem exponentPrefix_parent (i : Nat) (bound : i < 255) : exponentPrefix i = exponentPrefix (i + 1) / 2 := by
  unfold exponentPrefix
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  congr 2
  omega

private theorem exponentPrefix_bit (i : Nat) : exponent.testBit (254 - i) = decide (exponentPrefix (i + 1) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold exponentPrefix
  have same : 255 - (i + 1) = 254 - i := by omega
  rw [same]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem powerLoop_reference (s : CPU) (base : FieldElement) (ready : PowerReferenceInput s base) (n : Nat)
    (bound : n ≤ 255) : ProductChain base n (exponentPrefix n) (powerAccumulator (powerLoop s n)) := by
  induction n with
  | zero => exact .initial ready.initial
  | succ n ih =>
    let mid := powerLoop s n
    let sq := powerSquared mid
    have old := ih (by omega)
    rw [exponentPrefix_parent n (by omega)] at old
    have actual := powerIteration_products mid (ready.round n (by omega))
    have bit : exponentBit sq = decide (exponentPrefix (n + 1) % 2 = 1) :=
      (exponentBit_reference sq ⟨254 - n, by omega⟩ (ready.index n (by omega)) (ready.constant n (by omega))).trans
        (exponentPrefix_bit n)
    by_cases one : exponentPrefix (n + 1) % 2 = 1
    · have selected := actual.odd (bit.trans (by simp [one]))
      rw [ready.baseRead n (by omega)] at selected
      exact .squareMultiply old one selected.1 selected.2
    · have selected := actual.even (bit.trans (by simp [one]))
      exact .square old (by omega) selected

theorem powerLoop_productChain (s : CPU) (base : FieldElement) (ready : PowerReferenceInput s base) :
    ProductChain base 255 exponent (powerAccumulator (powerLoop s 255)) := by
  have result := powerLoop_reference s base ready 255 (by decide)
  rw [show exponentPrefix 255 = exponent by decide +kernel] at result
  exact result

end Crypto.Ed25519.PublicKey.RISCV64
