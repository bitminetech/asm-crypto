import Proofs.BlsFp2Mul.ARMRedcValue

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (correctionWord wordRadix)

private def nativePrefix (n : Nat) : List Arm64.Instr :=
  (List.range n).flatMap redcPass

attribute [local irreducible] runDecoded

private theorem prefix_value (s : Arm64.State) (constants : Constants s)
    (small : pack (wideWords s 0) < 2 * modulus * modulus) (n : Nat) (hn : n ≤ 6) :
    let out := runDecoded (nativePrefix n) s
    pack (wideWords out n) = reducedPrefix (pack (wideWords s 0)) n ∧ Stable s out := by
  induction n with
  | zero =>
    change pack (wideWords (runDecoded [] s) 0) = pack (wideWords s 0) ∧ Stable s (runDecoded [] s)
    have empty : runDecoded [] s = s := by simp only [runDecoded]
    rw [empty]
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨value, stable⟩ := ih (by omega)
    let mid := runDecoded (nativePrefix n) s
    have value : pack (wideWords mid n) = reducedPrefix (pack (wideWords s 0)) n := value
    have noWrap : pack (wideWords mid n) + correctionWord (pack (wideWords mid n)) * modulus <
        wordRadix ^ (12 - n) := by
      rw [value]
      exact prefix_no_wrap _ n (by omega) small
    obtain ⟨next, frame⟩ := pass_value mid n (by omega) (stable.constants constants) noWrap
    have program : nativePrefix (n + 1) = nativePrefix n ++ redcPass n := by
      simp only [nativePrefix, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change pack (wideWords (runDecoded (nativePrefix (n + 1)) s) (n + 1)) = _ ∧ _
    rw [program, run_append, prefix_step]
    exact ⟨next.trans (congrArg redcStep value), stable.trans frame⟩

theorem reduction_value (s : Arm64.State) (constants : Constants s)
    (small : pack (wideWords s 0) < 2 * modulus * modulus) :
    let out := runDecoded redcCode s
    pack (wideWords out 6) = redcWide (pack (wideWords s 0)) ∧ Stable s out :=
  prefix_value s constants small 6 (by decide)

end Crypto.BlsFp2Mul.ARM64
