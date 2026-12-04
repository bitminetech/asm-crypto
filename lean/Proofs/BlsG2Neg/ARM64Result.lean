import Proofs.BlsG2Neg.ARM64Serial

namespace Crypto.BlsG2Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Add.ARM64 (original_words lowOutside words_from_read)
open Crypto.BlsG1Neg.ARM64 (words_from_cells)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_word writeWords_outside)

theorem coefficients_from_cells {a : Word} {m n : Arm64.Memory}
    (valid : (⟨a, 96⟩ : Region).Valid)
    (agreement : ∀ p, (⟨a, 96⟩ : Region).Contains p → m.cells p = n.cells p) :
    readCoefficients m a = readCoefficients n a := by
  change a.toNat + 96 ≤ 2 ^ 64 at valid
  have highAddress : (a + 48#64).toNat = a.toNat + 48 := by
    rw [BitVec.toNat_add, show (48#64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega : a.toNat + 48 < 2 ^ 64)]
  unfold readCoefficients
  apply congrArg₂ Coefficients.mk
  · apply words_from_cells
    · change a.toNat + 48 ≤ 2 ^ 64
      omega
    · intro p inside
      apply agreement
      change a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + 96
      change a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + 48 at inside
      omega
  · apply words_from_cells
    · change (a + 48#64).toNat + 48 ≤ 2 ^ 64
      rw [highAddress]
      exact valid
    · intro p inside
      apply agreement
      change a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + 96
      change (a + 48#64).toNat ≤ p.toNat ∧ p.toNat < (a + 48#64).toNat + 48 at inside
      rw [highAddress] at inside
      omega

theorem read_disjoint {a b : Region} {m : Arm64.Memory}
    {n : Nat} (words : Nat → Word) (aWidth : a.bytes = 96) (bWidth : b.bytes = 8 * n)
    (aValid : a.Valid) (bValid : b.Valid) (separate : a.Disjoint b) :
    readCoefficients (writeWords m b.base words n) a.base = readCoefficients m a.base := by
  have same : (⟨a.base, 96⟩ : Region) = a := by cases a; simp_all
  apply coefficients_from_cells (by rwa [same])
  intro p inside
  rw [same] at inside
  apply writeWords_outside
  rw [← bWidth]
  exact caller_outside_delta _ bValid _ (fun h => separate p ⟨inside, h⟩)

private theorem read_written (m : Arm64.Memory) (base : Word) (words : Words) :
    readWords (Crypto.BlsFpNeg.ARM64.writeWords m base words) base = words := by
  apply words_from_read
  intro i
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem read_written_coordinate (m : Arm64.Memory) (base : Word) (words : Coefficients) :
    readCoefficients (writeCoordinate m base words) base = words := by
  cases words with
  | mk low high =>
    unfold readCoefficients writeCoordinate
    rw [original_words _ _ _ _ (lowOutside _), read_written, read_written]

theorem read_copied (m : Arm64.Memory) (src dst : Word) :
    readCoefficients (copyCoordinateWords m src dst) dst = readCoefficients m src := by
  have component (p : Word) (i : Fin 6) : nthWord (readWords m p) i.val =
      m.read64 (p + BitVec.ofNat 64 (8 * i.val)) := by
    fin_cases i <;> simp [readWords, nthWord]
  unfold readCoefficients
  apply congrArg₂ Coefficients.mk
  · apply words_from_read
    intro i
    rw [component]
    exact writeWords_word _ _ _ _ _ (by have := i.isLt; omega) (by decide)
  · apply words_from_read
    intro i
    have site (p : Word) :
        p + 48#64 + BitVec.ofNat 64 (8 * i.val) = p + BitVec.ofNat 64 (8 * (i.val + 6)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [site, component, site]
    exact writeWords_word _ _ _ _ _ (by have := i.isLt; omega) (by decide)

theorem serial_value {base : Word} {c : Invocation base} (start : Prepared c) (ret : Fp2Returned c)
    (finished : SerialResult c) :
    Crypto.BlsG2Neg.Result (pointAt c.cpu.mem (inputAddress c.cpu)) (pointAt (complete c.cpu).mem (outputAddress c.cpu)) := by
  let si := inputAddress c.cpu
  let di := outputAddress c.cpu
  have inRead (i : Fin 3) :
      readCoefficients (frameMem c.cpu 96#64) (coordinate si i) =
        readCoefficients c.cpu.mem (coordinate si i) := by
    exact read_disjoint (a := coordinateRegion si i) (b := frameRegion c.cpu) (n := 12) _ rfl rfl
      (coordinate_valid c.inputValid i) c.frameValid (fun p ⟨held, stack⟩ =>
        c.frameInput p ⟨stack, coordinate_inside c.inputValid i held⟩)
  have outputRead (i : Fin 3) (h : i ≠ 1) :
      readCoefficients (complete c.cpu).mem (coordinate di i) =
      readCoefficients (prepared c.cpu).mem (coordinate di i) := by
    rw [finished.memory, ret.memory]
    apply coefficients_from_cells (coordinate_valid c.outputValid i)
    intro p inside
    exact writeCoordinate_outside _ (coordinate_valid c.outputValid 1)
      (fun both => coordinate_disjoint c.outputValid c.outputValid (.inl rfl) h p ⟨inside, both⟩)
  apply result_of_coordinates
  · change (readCoefficients (complete c.cpu).mem (coordinate di 0)).bytes =
      (readCoefficients c.cpu.mem (coordinate si 0)).bytes
    apply congrArg Coefficients.bytes
    rw [outputRead 0 (by decide), start.memory, start.secondMemory]
    have earlier := read_disjoint (a := coordinateRegion di 0) (b := coordinateRegion di 2) (n := 12)
      (m := (firstCopy c.cpu).mem)
      (fun i => (firstCopy c.cpu).mem.read64 (coordinate si 2 + BitVec.ofNat 64 (8 * i))) rfl rfl
      (coordinate_valid c.outputValid 0) (coordinate_valid c.outputValid 2)
      (coordinate_disjoint c.outputValid c.outputValid (.inl rfl) (i := 0) (j := 2) (by decide))
    change readCoefficients (copyCoordinateWords _ (coordinate si 2) (coordinate di 2)) (coordinate di 0) =
      readCoefficients _ (coordinate di 0) at earlier
    rw [earlier, start.firstMemory, read_copied, inRead]
  · change (EthLib.Base.ByteOrder.ofLE (readCoefficients (complete c.cpu).mem (coordinate di 1)).bytes.c0,
      EthLib.Base.ByteOrder.ofLE (readCoefficients (complete c.cpu).mem (coordinate di 1)).bytes.c1) = _
    rw [finished.memory, ret.memory, read_written_coordinate]
    simpa only [Coefficients.bytes, Coefficients.values, ofLE_words] using ret.reference
  · change (readCoefficients (complete c.cpu).mem (coordinate di 2)).bytes =
      (readCoefficients c.cpu.mem (coordinate si 2)).bytes
    apply congrArg Coefficients.bytes
    rw [outputRead 2 (by decide), start.memory, start.secondMemory, read_copied, start.firstMemory]
    have earlier := read_disjoint (a := coordinateRegion si 2) (b := coordinateRegion di 0) (n := 12)
      (m := frameMem c.cpu 96#64)
      (fun i => (frameMem c.cpu 96#64).read64 (coordinate si 0 + BitVec.ofNat 64 (8 * i))) rfl rfl
      (coordinate_valid c.inputValid 2) (coordinate_valid c.outputValid 0)
      (coordinate_disjoint c.inputValid c.outputValid c.sameOrDisjoint (i := 2) (j := 0) (by decide))
    change readCoefficients (copyCoordinateWords _ (coordinate si 0) (coordinate di 0)) (coordinate si 2) =
      readCoefficients _ (coordinate si 2) at earlier
    rw [earlier, inRead]

theorem serial_frame_bytes {base : Word} {c : Invocation base} (start : Prepared c) (ret : Fp2Returned c)
    (finished : SerialResult c) (address : Word) (outside : ¬(scope base c.cpu).exclusive address) :
    (complete c.cpu).mem.cells address = c.cpu.mem.cells address := by
  have notStack : ¬(frameRegion c.cpu).Contains address := fun inside => outside (.inr inside)
  have notCoordinate (i : Fin 3) : ¬(coordinateRegion (outputAddress c.cpu) i).Contains address :=
    fun inside => outside (.inl (coordinate_inside c.outputValid i inside))
  rw [finished.memory, ret.memory, writeCoordinate_outside _ (coordinate_valid c.outputValid 1) (notCoordinate 1)]
  exact start.frame notStack (notCoordinate 0) (notCoordinate 2)

end Crypto.BlsG2Neg.ARM64
