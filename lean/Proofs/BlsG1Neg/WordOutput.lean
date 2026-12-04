import Proofs.BlsG1Neg.ARM64Layout
import Proofs.BlsG1Neg.CopyMemory

namespace Crypto.BlsG1Neg

open Crypto.Baseline
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid coordinates_disjoint wholePoint)
open Crypto.HMACSHA256.ARM64 (Addr writeWords writeWords_word)

theorem fp_words_written (m : Arm64.Memory) (base : Addr) (words : Words) :
    readWords (writeWords m base (nthWord words) 6) base = words := by
  cases words with
  | mk w0 w1 w2 w3 w4 w5 =>
    have written (i : Fin 6) := writeWords_word m base
      (nthWord ⟨w0, w1, w2, w3, w4, w5⟩) 6 i.val i.isLt (by decide)
    have zero := written 0
    change (writeWords m base _ 6).read64 (base + 0#64) = w0 at zero
    rw [BitVec.add_zero] at zero
    unfold readWords
    rw [zero, show (writeWords m base _ 6).read64 (base + 8) = w1 from written 1,
      show (writeWords m base _ 6).read64 (base + 16) = w2 from written 2,
      show (writeWords m base _ 6).read64 (base + 24) = w3 from written 3,
      show (writeWords m base _ 6).read64 (base + 32) = w4 from written 4,
      show (writeWords m base _ 6).read64 (base + 40) = w5 from written 5]

theorem separate_words {m : Arm64.Memory} {src dst : Addr} {n : Nat}
    (words : Nat → Addr) (sourceValid : (copyRegion src 6).Valid)
    (destinationValid : (copyRegion dst n).Valid) (disjoint : (copyRegion src 6).Disjoint (copyRegion dst n)) :
    readWords (writeWords m dst words n) src = readWords m src := by
  have reads := disjoint_words_unchanged (m := m) words sourceValid destinationValid disjoint
  have zero := reads 0
  change (writeWords m dst words n).read64 (src + 0#64) = m.read64 (src + 0#64) at zero
  rw [BitVec.add_zero] at zero
  unfold readWords
  rw [zero, show (writeWords m dst words n).read64 (src + 8) = m.read64 (src + 8) from reads 1,
    show (writeWords m dst words n).read64 (src + 16) = m.read64 (src + 16) from reads 2,
    show (writeWords m dst words n).read64 (src + 24) = m.read64 (src + 24) from reads 3,
    show (writeWords m dst words n).read64 (src + 32) = m.read64 (src + 32) from reads 4,
    show (writeWords m dst words n).read64 (src + 40) = m.read64 (src + 40) from reads 5]

theorem other_coordinate_words {m : Arm64.Memory} {base : Addr} {i j : Fin 3}
    (words : Nat → Addr) (valid : (wholePoint base).Valid) (different : i ≠ j) :
    readWords (writeWords m (coordinate base j) words 6) (coordinate base i) = readWords m (coordinate base i) :=
  separate_words words (coordinate_valid valid i) (coordinate_valid valid j) (coordinates_disjoint valid different)

end Crypto.BlsG1Neg
