import Proofs.BlsFp2Mul.ARMProductRows

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrMul (pack pack_append addWords lowProducts highProducts)
open Crypto.Kzg.FrMul.ARM64 (load)
open Crypto.BlsFpMul (wordRadix)

attribute [local irreducible] runDecoded

private theorem row_length (s : Arm64.State) (offset count : Nat) (limit : offset + count ≤ 12) :
    (rowWords s offset count).length = count := by
  simp [rowWords, wideRegisters]
  omega

private theorem split_row (s : Arm64.State) (i : Nat) (range : i ≤ 5) :
    rowWords s 0 (i + 6) = rowWords s 0 i ++ rowWords s i 6 ∧
    rowWords s 0 (i + 7) = rowWords s 0 i ++ rowWords s i 7 ∧
    rowWords s i 7 = rowWords s i 1 ++ rowWords s (i + 1) 6 ∧
    rowWords s 0 (i + 1) = rowWords s 0 i ++ rowWords s i 1 := by
  interval_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem prefix_after_load (s : Arm64.State) (i n off : Nat)
    (valid : s.mem.canRead (s.readReg64 .x25 + BitVec.ofNat 64 off) 8 = true) :
    let seeded := runDecoded [load .x22 .x25 (BitVec.ofNat 64 off)] s
    seeded.readReg64 .x22 = s.mem.read64 (s.readReg64 .x25 + BitVec.ofNat 64 off) ∧
      rowWords seeded i n = rowWords s i n ∧ ProductFrame s seeded := by
  simp only [Arm64.Reg.x25] at valid
  have leave (r : Arm64.Reg) (distinct : r ≠ .x22) :
      (runDecoded [load .x22 .x25 (BitVec.ofNat 64 off)] s).readReg64 r = s.readReg64 r := by
    cases r <;>
      simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, load,
        Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
        Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64,
        Arm64.Reg.x22, valid] at distinct ⊢
    rename_i r
    by_cases zero : r = 31#5
    · simp [Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, zero]
    · simp [trace_read_write_reg64 _ _ _ _ zero, zero, distinct, Ne.symm distinct]
  refine ⟨?_, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, load,
      Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64,
      valid, Arm64.Reg.x22, Arm64.Reg.x25]
  · apply List.map_congr_left
    intro r hr
    have inWide := List.mem_of_mem_drop (List.mem_of_mem_take hr)
    exact leave r (by intro same; subst r; simp [wideRegisters, Arm64.Reg.x22] at inWide)
  · simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, load,
      Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.writeReg, valid]
  · simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, load,
      Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.writeReg, valid]
  · exact leave _ (by decide)
  · simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, load,
      Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.writeReg, valid]
  · exact leave _ (by decide)
  · exact leave _ (by decide)
  · apply List.map_congr_left
    intro r hr
    exact leave r (by intro same; subst r; simp [multiplicandRegisters, Arm64.Reg.x22] at hr)
  · exact leave _ (by decide)
  · exact leave _ (by decide)
  · exact leave _ (by decide)

theorem round_effect (s : Arm64.State) (i : Nat) (positive : 0 < i) (range : i ≤ 5)
    (valid : s.mem.canRead (s.readReg64 .x25 + BitVec.ofNat 64 (8 * i)) 8 = true) :
    let out := runDecoded (productRound i) s
    pack (rowWords out 0 (i + 7)) = pack (rowWords s 0 (i + 6)) +
      wordRadix ^ i * (pack (multiplicand s) *
        (s.mem.read64 (s.readReg64 .x25 + BitVec.ofNat 64 (8 * i))).toNat) ∧ ProductFrame s out := by
  let seeded := runDecoded [load .x22 .x25 (BitVec.ofNat 64 (8 * i))] s
  let lower := runDecoded (productLow i) seeded
  let upper := runDecoded (productHigh i) lower
  obtain ⟨digit, _, start⟩ := prefix_after_load s i 6 (8 * i) valid
  have beforeLow : rowWords seeded i 6 = rowWords s i 6 :=
    (prefix_after_load s i 6 (8 * i) valid).2.1
  have beforePrefix : rowWords seeded 0 i = rowWords s 0 i :=
    (prefix_after_load s 0 i (8 * i) valid).2.1
  obtain ⟨lowValue, lowPrefix, lowDigit, lowFrame⟩ := low_row seeded i positive range
  obtain ⟨highValue, highPrefix, highFrame⟩ := high_row lower i positive range
  have keptPrefix : rowWords upper 0 i = rowWords s 0 i := by
    have same := highPrefix
    rw [(split_row upper i range).2.2.2, (split_row lower i range).2.2.2] at same
    have eq := congrArg (fun w => List.take i w) same
    rw [lowPrefix, beforePrefix] at eq
    simpa [List.take_append, row_length, show i ≤ 12 by omega] using eq
  have sameMultiplicand : multiplicand seeded = multiplicand s := start.multiplicand
  let q := seeded.readReg64 .x22
  have arithmetic (next : List Crypto.Poly1305.Word) (w : Crypto.Poly1305.Word) :
      (addWords (w :: next) (0 :: highProducts (multiplicand s) q) false).1 =
        w :: (addWords next (highProducts (multiplicand s) q) false).1 := by
    have neutral : Crypto.Poly1305.addWord w 0 false = (w, false) := by
      simp [Crypto.Poly1305.addWord, Crypto.Poly1305.radix, Nat.not_le_of_lt w.isLt]
    rw [addWords, neutral]
  have calculated : rowWords upper i 7 = appendProduct (rowWords s i 6) (multiplicand s) q := by
    have lowerValue : rowWords lower i 7 =
        (addWords (rowWords s i 6 ++ [0]) (lowProducts (multiplicand s) q ++ [0]) false).1 := by
      simpa only [beforeLow, sameMultiplicand, q] using lowValue
    simp only [appendProduct, ← lowerValue]
    rw [(split_row upper i range).2.2.1, highValue, (split_row lower i range).2.2.1]
    have digitLow : lower.readReg64 .x22 = q := lowDigit
    rw [lowFrame.multiplicand, sameMultiplicand, digitLow]
    have same := highPrefix
    rw [(split_row upper i range).2.2.2, (split_row lower i range).2.2.2] at same
    rw [keptPrefix, lowPrefix, beforePrefix] at same
    rw [List.append_cancel_left same]
    obtain ⟨word, hword⟩ : ∃ w, rowWords lower i 1 = [w] := by
      have len := row_length lower i 1 (by omega)
      exact List.length_eq_one_iff.mp len
    rw [hword]
    simpa using (arithmetic (rowWords lower (i + 1) 6) word).symm
  have splitCode : productRound i =
      ([load .x22 .x25 (BitVec.ofNat 64 (8 * i))] ++ productLow i) ++ productHigh i := rfl
  change pack (rowWords (runDecoded (productRound i) s) 0 (i + 7)) = _ ∧ _
  rw [splitCode, run_append, run_append]
  refine ⟨?_, (start.trans lowFrame).trans highFrame⟩
  change pack (rowWords upper 0 (i + 7)) = _
  have digitValue : q = _ := digit
  rw [(split_row upper i range).2.1, (split_row s i range).1, keptPrefix, calculated,
    pack_append, pack_append, append_product _ _ _ (row_length s i 6 (by omega)) (by rfl),
    row_length s 0 i (by omega), digitValue, Nat.mul_add, Nat.add_assoc]

end Crypto.BlsFp2Mul.ARM64
