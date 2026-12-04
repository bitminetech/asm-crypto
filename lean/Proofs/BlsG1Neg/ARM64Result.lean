import Proofs.BlsG1Neg.ARM64Serial

namespace Crypto.BlsG1Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_word writeWords_outside)

private theorem disjoint_after_writing (m : Arm64.Memory) (a b : Region) (n : Nat) (words : Nat → Word)
    (length : b.bytes = 8 * n) (aValid : a.Valid) (bValid : b.Valid)
    (separate : a.Disjoint b) (aWidth : a.bytes = 48) :
    readWords (writeWords m b.base words n) a.base = readWords m a.base := by
  have same : (⟨a.base, 48⟩ : Region) = a := by cases a; simp_all
  apply words_from_cells (by rwa [same])
  intro address owned
  rw [same] at owned
  apply writeWords_outside
  rw [← length]
  exact caller_outside_delta _ bValid _ (fun other => separate address ⟨owned, other⟩)

private theorem read_other {base : Word} (valid : (wholePoint base).Valid) {i j : Fin 3} (different : i ≠ j)
    (m : Arm64.Memory) (words : Nat → Word) :
    readWords (writeWords m (coordinate base j) words 6) (coordinate base i) =
      readWords m (coordinate base i) :=
  disjoint_after_writing m (coordinateRegion base i) (coordinateRegion base j) 6 words rfl
    (coordinate_valid valid i) (coordinate_valid valid j) (coordinates_disjoint valid different) rfl

private theorem read_fp_output (m : Arm64.Memory) (base : Word) (words : Words) :
    readWords (Crypto.BlsFpNeg.ARM64.writeWords m base words) base = words := by
  cases words with
  | mk w0 w1 w2 w3 w4 w5 =>
    have fact (i : Fin 6) :=
      writeWords_word m base (nthWord ⟨w0, w1, w2, w3, w4, w5⟩) 6 i.val i.isLt (by decide)
    have h0 := fact 0
    have h1 := fact 1
    have h2 := fact 2
    have h3 := fact 3
    have h4 := fact 4
    have h5 := fact 5
    simp only [readWords, Crypto.BlsFpNeg.ARM64.writeWords]
    change (writeWords m base (nthWord ⟨w0, w1, w2, w3, w4, w5⟩) 6).read64 (base + 0#64) = w0 at h0
    rw [BitVec.add_zero] at h0
    change (writeWords m base (nthWord ⟨w0, w1, w2, w3, w4, w5⟩) 6).read64 (base + 8) = w1 at h1
    change (writeWords m base (nthWord ⟨w0, w1, w2, w3, w4, w5⟩) 6).read64 (base + 16) = w2 at h2
    change (writeWords m base (nthWord ⟨w0, w1, w2, w3, w4, w5⟩) 6).read64 (base + 24) = w3 at h3
    change (writeWords m base (nthWord ⟨w0, w1, w2, w3, w4, w5⟩) 6).read64 (base + 32) = w4 at h4
    change (writeWords m base (nthWord ⟨w0, w1, w2, w3, w4, w5⟩) 6).read64 (base + 40) = w5 at h5
    rw [h0, show _ = w1 from h1, show _ = w2 from h2, show _ = w3 from h3,
      show _ = w4 from h4, show _ = w5 from h5]

theorem serial_value {base : Word} {c : Invocation base} (start : Prepared c) (returned : FpReturned c)
    (finished : SerialResult c) :
    Crypto.BlsG1Neg.Result (pointAt c.cpu.mem (inputAddress c.cpu)) (pointAt (complete c.cpu).mem (outputAddress c.cpu)) := by
  apply result_of_coordinates
  · unfold pointAt
    simp only
    apply congrArg Words.bytes
    rw [finished.memory, returned.memory, Crypto.BlsFpNeg.ARM64.writeWords,
      read_other c.outputValid (by decide : (0 : Fin 3) ≠ 1),
      start.memory, start.secondMemory, copyCoordinateWords, read_other c.outputValid (by decide : (0 : Fin 3) ≠ 2),
      start.firstMemory, copyCoordinateWords, copied_words]
    apply disjoint_after_writing c.cpu.mem (coordinateRegion (inputAddress c.cpu) 0) (frameRegion c.cpu) 12 _ rfl
      (coordinate_valid c.inputValid 0) c.frameValid _ rfl
    intro p ⟨input, stack⟩
    exact c.frameInput p ⟨stack, coordinate_inside c.inputValid 0 input⟩
  · unfold pointAt
    simp only
    rw [finished.memory, returned.memory, read_fp_output]
    exact returned.reference
  · unfold pointAt
    simp only
    apply congrArg Words.bytes
    rw [finished.memory, returned.memory, Crypto.BlsFpNeg.ARM64.writeWords,
      read_other c.outputValid (by decide : (2 : Fin 3) ≠ 1),
      start.memory, start.secondMemory, copyCoordinateWords, copied_words, start.firstMemory, copyCoordinateWords]
    have separate : (coordinateRegion (inputAddress c.cpu) 2).Disjoint
        (coordinateRegion (outputAddress c.cpu) 0) :=
      fun p ⟨input, output⟩ => c.disjoint p ⟨coordinate_inside c.inputValid 2 input, coordinate_inside c.outputValid 0 output⟩
    refine (disjoint_after_writing (frameMem c.cpu 96#64) (coordinateRegion (inputAddress c.cpu) 2)
      (coordinateRegion (outputAddress c.cpu) 0) 6 _ rfl (coordinate_valid c.inputValid 2)
      (coordinate_valid c.outputValid 0) separate rfl).trans ?_
    apply disjoint_after_writing c.cpu.mem (coordinateRegion (inputAddress c.cpu) 2) (frameRegion c.cpu) 12 _ rfl
      (coordinate_valid c.inputValid 2) c.frameValid _ rfl
    intro p ⟨input, stack⟩
    exact c.frameInput p ⟨stack, coordinate_inside c.inputValid 2 input⟩

theorem serial_frame_bytes {base : Word} {c : Invocation base} (start : Prepared c) (returned : FpReturned c)
    (finished : SerialResult c) (address : Word) (outside : ¬(scope base c.cpu).exclusive address) :
    (complete c.cpu).mem.cells address = c.cpu.mem.cells address := by
  have notStack : ¬(frameRegion c.cpu).Contains address := fun inside => outside (.inr inside)
  have notCoordinate (i : Fin 3) : ¬(coordinateRegion (outputAddress c.cpu) i).Contains address :=
    fun inside => outside (.inl (coordinate_inside c.outputValid i inside))
  rw [finished.memory, returned.memory, Crypto.BlsFpNeg.ARM64.writeWords,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ (coordinate_valid c.outputValid 1) _ (notCoordinate 1))]
  exact start.frame notStack (notCoordinate 0) (notCoordinate 2)

end Crypto.BlsG1Neg.ARM64
