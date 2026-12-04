import Proofs.X25519.X86PointEntry
import Proofs.X25519.ARM64Initialize
import Proofs.Keccak256.WordFrame

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Add.ARM64 (storeWords)
open Crypto.ARM64.Imported (address_reconstruct write64_cells_outside)
open Crypto.Keccak256 (wordAddress wordAddress_ne_of_bounds)

private theorem byte_cell (m : Arm64.Memory) (p v : Val) (i : Fin 8) :
    let a := p + BitVec.ofNat 64 i.val
    (m.write64 p v).cells a =
      some ((m.rawPerm a).map (fun perm => {perm with lazyFree := false}), v.extractLsb' (8 * i.val) 8) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;>
    simp (config := {decide := true}) [Arm64.Memory.write64, Arm64.Memory.write8, Arm64.Memory.rawPerm,
      BitVec.add_right_inj]
  all_goals split <;> simp_all

private theorem store_commutes (m : Arm64.Memory) (p q v w : Val)
    (apart : ∀ i j : Fin 8, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val) :
    (m.write64 p v).write64 q w = (m.write64 q w).write64 p v := by
  apply Arm64.Memory.ext
  funext a
  by_cases close : (a - p).toNat < 8
  · let i : Fin 8 := ⟨(a - p).toNat, close⟩
    have atP : p + BitVec.ofNat 64 i.val = a := address_reconstruct _ _
    have far : 8 ≤ (a - q).toNat := by
      by_contra! near
      let j : Fin 8 := ⟨(a - q).toNat, near⟩
      exact apart i j (atP.trans (address_reconstruct q a).symm)
    rw [write64_cells_outside _ _ _ _ far, ← atP, byte_cell, byte_cell]
    rw [Arm64.Memory.rawPerm, Arm64.Memory.rawPerm, atP, write64_cells_outside _ _ _ _ far]
  · have far : 8 ≤ (a - p).toNat := Nat.le_of_not_gt close
    rw [write64_cells_outside _ _ _ _ far]
    by_cases near : (a - q).toNat < 8
    · let j : Fin 8 := ⟨(a - q).toNat, near⟩
      have atQ : q + BitVec.ofNat 64 j.val = a := address_reconstruct _ _
      rw [← atQ, byte_cell, byte_cell, Arm64.Memory.rawPerm, Arm64.Memory.rawPerm,
        atQ, write64_cells_outside _ _ _ _ far]
    · rw [write64_cells_outside _ _ _ _ (Nat.le_of_not_gt near),
        write64_cells_outside _ _ _ _ far, write64_cells_outside _ _ _ _ (Nat.le_of_not_gt near)]

private theorem commute_words (m : Arm64.Memory) (sp v w : Val) (i j : Nat)
    (iBound : i < 2 ^ 61) (jBound : j < 2 ^ 61) (distinct : i ≠ j) :
    (m.write64 (wordAddress sp i) v).write64 (wordAddress sp j) w =
      (m.write64 (wordAddress sp j) w).write64 (wordAddress sp i) v :=
  store_commutes _ _ _ _ _ (wordAddress_ne_of_bounds iBound jBound distinct)

private def writeSequence (s : Cpu) (seq : List (Nat × Fin 4)) : Arm64.Memory :=
  seq.foldl (fun m (n, j) => m.write64 (wordAddress (s.regs.get .rsp) n) (coordinateWord s j)) (byteView s.mem)

private def interleaved : List (Nat × Fin 4) := [(4, 0), (16, 0), (5, 1), (17, 1), (6, 2), (18, 2), (7, 3), (19, 3)]
private def ordered : List (Nat × Fin 4) := [(4, 0), (5, 1), (6, 2), (7, 3), (16, 0), (17, 1), (18, 2), (19, 3)]

private theorem read_schedule (s : Cpu) :
    writeSequence s interleaved = writeSequence s ordered := by
  have order : interleaved.Perm ordered := by decide +kernel
  unfold writeSequence
  rw [order.foldl_eq' (init := byteView s.mem)]
  intro x hx y hy mem
  by_cases same : x = y
  · subst y
    rfl
  · apply commute_words
    · change x.1 < 2 ^ 61
      have bounded : ∀ p ∈ interleaved, p.1 < 20 := by decide +kernel
      have := bounded x hx
      omega
    · change y.1 < 2 ^ 61
      have bounded : ∀ p ∈ interleaved, p.1 < 20 := by decide +kernel
      have := bounded y hy
      omega
    · have unique : ∀ p ∈ interleaved, ∀ q ∈ interleaved, p.1 = q.1 → p = q := by decide +kernel
      exact fun equal => same (unique x hx y hy equal)

set_option maxHeartbeats 1800000 in
theorem coordinate_image (s : Cpu) :
    let w := maskCoordinateWords (memoryWords s (s.regs.get .rsi))
    byteView (coordinateMemory s) = storeWords (storeWords (byteView s.mem)
      (s.regs.get .rsp + 32) w) (s.regs.get .rsp + 128) w := by
  have projected : byteView (coordinateMemory s) = writeSequence s interleaved := by
    simp only [coordinateMemory, writeSequence, interleaved, List.foldl_cons, List.foldl_nil,
      storeCoordinateWord, byteView_write64]
    rfl
  rw [projected, read_schedule]
  simp only [writeSequence, ordered, List.foldl_cons, List.foldl_nil,
    storeWords, coordinateWord, memoryWords, maskCoordinateWords, wordAddress, BitVec.add_assoc]
  have h0 : BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0 := rfl
  have h1 : BitVec.ofNat 64 (8 * (1 : Fin 4).val) = 8 := rfl
  have h2 : BitVec.ofNat 64 (8 * (2 : Fin 4).val) = 16 := rfl
  have h3 : BitVec.ofNat 64 (8 * (3 : Fin 4).val) = 24 := rfl
  have sourceZero : s.regs.get .rsi + (0 : Val) = s.regs.get .rsi := BitVec.add_zero _
  simp (config := {decide := true}) only [h0, h1, h2, h3, Nat.reduceMul,
    if_true, if_false, sourceZero, BitVec.reduceAdd]
  rfl

set_option maxHeartbeats 1800000 in
theorem point_image (s : Cpu) :
    let one : Words := ⟨1, 0, 0, 0⟩
    let zero : Words := ⟨0, 0, 0, 0⟩
    byteView (pointMemory s) =
      storeWords (storeWords (storeWords (byteView s.mem) (s.regs.get .rsp + 160) one)
        (s.regs.get .rsp + 64) one) (s.regs.get .rsp + 96) zero := by
  simp only [pointMemory, storeWords, pointWords, List.foldl_cons, List.foldl_nil, byteView_write64,
    BitVec.add_assoc]
  rfl

end Crypto.X25519.Ladder.X86_64
