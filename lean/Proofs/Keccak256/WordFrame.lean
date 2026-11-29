import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Keccak256

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)

abbrev Address := BitVec 64

def wordAddress (stack : Address) (word : Nat) : Address :=
  stack + BitVec.ofNat 64 (8 * word)

theorem wordAddress_byte (base : Address) (word : Nat) (i : Fin 8) :
    wordAddress base word + BitVec.ofNat 64 i.val = base + BitVec.ofNat 64 (8 * word + i.val) := by
  rw [wordAddress, BitVec.ofNat_add, BitVec.add_assoc]

theorem wordAddress_distance (base : Address) {word : Nat} (bounded : word < 2^61) (i : Fin 8) :
    (wordAddress base word + BitVec.ofNat 64 i.val - base).toNat = 8 * word + i.val := by
  rw [wordAddress_byte, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

theorem outside_word_of_distance {base p : Address} {word : Nat} (bound : word < 2^61)
    (outside : 8 * (word + 1) ≤ (p - base).toNat) :
    8 ≤ (p - wordAddress base word).toNat := by
  by_contra! near
  let byte : Fin 8 := ⟨(p - wordAddress base word).toNat, near⟩
  have location : wordAddress base word + BitVec.ofNat 64 byte.val = p := address_reconstruct _ _
  rw [← location, wordAddress_distance base bound byte] at outside
  have := byte.isLt
  omega

def stackWord (offset : Address) : Option Nat := do
  guard (offset.toNat % 8 = 0 ∧ offset.toNat < 400)
  return offset.toNat / 8

theorem stackWord_offset {offset : Address} {word : Nat} (decoded : stackWord offset = some word) :
    word < 50 ∧ BitVec.ofNat 64 (8 * word) = offset := by
  unfold stackWord at decoded
  by_cases valid : offset.toNat % 8 = 0 ∧ offset.toNat < 400
  · have slot : offset.toNat / 8 = word := by simpa [valid] using decoded
    refine ⟨by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    have same : 8 * word = offset.toNat := by omega
    simp [same]
  · simp [valid] at decoded

theorem wordAddress_ne_of_bounds {stack : Address} {i j : Nat} (first : i < 2^61) (second : j < 2^61)
    (different : i ≠ j) (k l : Fin 8) :
    wordAddress stack i + BitVec.ofNat 64 k.val ≠ wordAddress stack j + BitVec.ofNat 64 l.val := by
  intro eq
  simp only [wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at eq
  have same := congrArg BitVec.toNat eq
  have left : 8 * i + k.val < 2 ^ 64 := by have := k.isLt; omega
  have right : 8 * j + l.val < 2 ^ 64 := by have := l.isLt; omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at same
  exact different (by have := k.isLt; have := l.isLt; omega)

theorem wordAddress_ne {stack : Address} {i j : Nat} (first : i < 50) (second : j < 50)
    (different : i ≠ j) (k l : Fin 8) :
    wordAddress stack i + BitVec.ofNat 64 k.val ≠ wordAddress stack j + BitVec.ofNat 64 l.val :=
  wordAddress_ne_of_bounds (by omega) (by omega) different k l

theorem readWord_write_same (m : Arm64.Memory) (address value : Address) :
    (m.write64 address value).read64 address = value := by
  simpa [writeWords] using writeWords_word m address (fun _ => value) 1 0 (by decide) (by decide)

theorem readWord_write_outside (m : Arm64.Memory) (read write value : Address)
    (disjoint : ∀ i j : Fin 8, read + BitVec.ofNat 64 i.val ≠ write + BitVec.ofNat 64 j.val) :
    (m.write64 write value).read64 read = m.read64 read := by
  apply read64_eq_of_cells
  intro i
  apply write64_cells_outside
  by_contra! near
  let address := read + BitVec.ofNat 64 i.val
  let j : Fin 8 := ⟨(address - write).toNat, near⟩
  exact disjoint i j (address_reconstruct write address).symm

theorem readWord_write_word (m : Arm64.Memory) (stack value : Address)
    {i j : Nat} (first : i < 50) (second : j < 50) :
    (m.write64 (wordAddress stack j) value).read64 (wordAddress stack i) =
      if i = j then value else m.read64 (wordAddress stack i) := by
  split
  next same => subst j; exact readWord_write_same _ _ _
  next different =>
    exact readWord_write_outside _ _ _ _ (wordAddress_ne first second different)

theorem writeWords_congr (m : Arm64.Memory) (base : Address) (a b : Nat → Address) (n : Nat)
    (same : ∀ i < n, a i = b i) :
    writeWords m base a n = writeWords m base b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [writeWords]
    rw [ih (fun i smaller => same i (by omega)), same n (by omega)]

end Crypto.Keccak256
