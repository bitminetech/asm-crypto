import Proofs.BlsFp2Mul.ARMProductRounds
import Proofs.BlsFp2Mul.ARMProductInit

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrMul (pack pack_append addWords lowProducts highProducts)
open Crypto.Kzg.FrMul.ARM64 (load)
open Crypto.BlsFpMul (wordRadix)
open Crypto.BlsFpMul.ARM64 (TableReads)

abbrev digit (s : Arm64.State) (i : Nat) :=
  s.mem.read64 (s.readReg64 .x25 + BitVec.ofNat 64 (8 * i))

def rightWords (s : Arm64.State) : List Crypto.Poly1305.Word :=
  [digit s 0, digit s 1, digit s 2, digit s 3, digit s 4, digit s 5]

theorem ProductFrame.keep_right {s t : Arm64.State} (frame : ProductFrame s t)
    (borrow : TableReads s.mem (s.readReg64 .x25)) : TableReads t.mem (t.readReg64 .x25) := by
  rw [frame.memory, frame.source]
  exact borrow

attribute [local irreducible] runDecoded

private theorem initial_value (s : Arm64.State) (borrow : TableReads s.mem (s.readReg64 .x25)) :
    let out := runDecoded initializeProduct s
    pack (rowWords out 0 7) = pack (multiplicand s) * (digit s 0).toNat ∧ ProductFrame s out := by
  let seeded := runDecoded [load .x22 .x25 0] s
  let lower := runDecoded initializeLow seeded
  let answer := runDecoded initializeHigh lower
  have loan : s.mem.canRead (s.readReg64 .x25 + BitVec.ofNat 64 0) 8 = true := by simpa using borrow.first
  obtain ⟨value, _, start⟩ := prefix_after_load s 0 6 0 loan
  obtain ⟨low, lowFactor, middle⟩ := initial_low seeded
  obtain ⟨high, finish⟩ := initial_high lower
  have bits : seeded.readReg64 .x22 = digit s 0 := value
  have holds : multiplicand seeded = multiplicand s := start.multiplicand
  have lowerFactor : lower.readReg64 .x22 = seeded.readReg64 .x22 := lowFactor
  have low : rowWords lower 0 6 = lowProducts (multiplicand s) (digit s 0) := by
    simpa only [holds, bits] using low
  have words : rowWords answer 0 7 = appendProduct (List.replicate 6 0) (multiplicand s) (digit s 0) := by
    have upper := high
    rw [low, middle.multiplicand, holds, lowerFactor, bits] at upper
    simp only [appendProduct]
    have count : (lowProducts (multiplicand s) (digit s 0) ++ [0]).length = 7 := rfl
    have initAdd : (addWords (List.replicate 6 (0 : Crypto.Poly1305.Word) ++ [0])
        (lowProducts (multiplicand s) (digit s 0) ++ [0]) false).1 =
        lowProducts (multiplicand s) (digit s 0) ++ [0] := by
      exact addWords_zero (lowProducts (multiplicand s) (digit s 0) ++ [0])
    rw [initAdd]
    exact upper
  change pack (rowWords (runDecoded initializeProduct s) 0 7) = _ ∧ _
  rw [initializeProduct, run_append, run_append]
  refine ⟨?_, (start.trans middle).trans finish⟩
  change pack (rowWords answer 0 7) = _
  rw [words, append_product _ _ _ (by rfl) (by rfl)]
  simp [pack]

private theorem read_digit (s : Arm64.State) (borrow : TableReads s.mem (s.readReg64 .x25))
    (i : Nat) (small : i < 6) : s.mem.canRead (s.readReg64 .x25 + BitVec.ofNat 64 (8 * i)) 8 = true := by
  interval_cases i
  · simpa using borrow.first
  · exact borrow.second
  · exact borrow.third
  · exact borrow.fourth
  · exact borrow.fifth
  · exact borrow.sixth

private def productPrefix (n : Nat) : List Arm64.Instr :=
  initializeProduct ++ ((List.range n).map (· + 1)).flatMap productRound

private theorem prefix_value (s : Arm64.State) (borrow : TableReads s.mem (s.readReg64 .x25))
    (n : Nat) (limit : n ≤ 5) :
    let out := runDecoded (productPrefix n) s
    pack (rowWords out 0 (n + 7)) = pack (multiplicand s) * pack ((rightWords s).take (n + 1)) ∧
      ProductFrame s out := by
  induction n with
  | zero =>
    have initial := initial_value s borrow
    change pack (rowWords (runDecoded initializeProduct s) 0 7) =
        pack (multiplicand s) * pack [digit s 0] ∧ _
    simpa only [pack, Nat.mul_zero, Nat.add_zero] using initial
  | succ n ih =>
    let previous := runDecoded (productPrefix n) s
    obtain ⟨partialValue, kept⟩ := ih (by omega)
    have digits := kept.keep_right borrow
    have nSmall : n ≤ 4 := by omega
    have good : n + 1 ≤ 5 := limit
    obtain ⟨nextValue, frame⟩ := round_effect previous (n + 1) (by omega) good
      (read_digit previous digits (n + 1) (by omega))
    have program : productPrefix (n + 1) = productPrefix n ++ productRound (n + 1) := by
      simp only [productPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    have addDigit : (rightWords s).take (n + 1 + 1) =
        (rightWords s).take (n + 1) ++ [digit s (n + 1)] := by
      interval_cases n <;> rfl
    have digitFrame :
        previous.mem.read64 (previous.readReg64 .x25 + BitVec.ofNat 64 (8 * (n + 1))) = digit s (n + 1) := by
      change (runDecoded (productPrefix n) s).mem.read64
        ((runDecoded (productPrefix n) s).readReg64 .x25 + _) = _
      simp only [digit, kept.memory, kept.source]
    have prefixSize : ((rightWords s).take (n + 1)).length = n + 1 := by
      simpa only [List.length_take, rightWords, List.length_cons, List.length_nil] using Nat.min_eq_left (good.trans (by decide : 5 ≤ 6))
    have partialValue : pack (rowWords previous 0 (n + 7)) =
        pack (multiplicand s) * pack ((rightWords s).take (n + 1)) := partialValue
    change pack (rowWords (runDecoded (productPrefix (n + 1)) s) 0 (n + 1 + 7)) = _ ∧ _
    rw [program, run_append]
    refine ⟨?_, kept.trans frame⟩
    rw [nextValue, kept.multiplicand, digitFrame, show n+1+6 = n+7 by omega, partialValue,
        addDigit, pack_append, prefixSize, Nat.mul_add]
    simp only [pack, Nat.mul_zero, Nat.add_zero]
    ring

theorem product_value (s : Arm64.State) (borrow : TableReads s.mem (s.readReg64 .x25)) :
    let out := runDecoded productCode s
    pack (wideWords out 0) = pack (multiplicand s) * pack (rightWords s) ∧ ProductFrame s out :=
  prefix_value s borrow 5 (by decide)

end Crypto.BlsFp2Mul.ARM64
