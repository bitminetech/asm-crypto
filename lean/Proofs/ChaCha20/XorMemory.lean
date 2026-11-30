import Proofs.ChaCha20.BlockMemory
import Proofs.Keccak256.WordFrame
import Proofs.ARM64.ImportedWholeCall

namespace Crypto.ChaCha20

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.Keccak256 (readWord_write_same)

def atByte (base : Address) (i : Nat) := base + BitVec.ofNat 64 i

def xorByte (mem : Arm64.Memory) (source stream target : Address) : Arm64.Memory :=
  mem.write8 target (mem.read8 source ^^^ mem.read8 stream)

def xorWord (mem : Arm64.Memory) (source stream target : Address) : Arm64.Memory :=
  mem.write64 target (mem.read64 source ^^^ mem.read64 stream)

theorem xorByte_cells (mem : Arm64.Memory) (src ks dst addr : Address) (away : addr ≠ dst) :
    (xorByte mem src ks dst).cells addr = mem.cells addr := by
  simp [xorByte, Arm64.Memory.write8, away]

theorem xorByte_read (mem : Arm64.Memory) (src ks dst : Address) :
    (xorByte mem src ks dst).read8 dst = mem.read8 src ^^^ mem.read8 ks := by
  simp [xorByte, Arm64.Memory.read8, Arm64.Memory.write8]

theorem xorWord_cells (mem : Arm64.Memory) (src ks dst addr : Address)
    (away : 8 ≤ (addr - dst).toNat) :
    (xorWord mem src ks dst).cells addr = mem.cells addr :=
  write64_cells_outside _ _ _ _ away

private theorem extract_xor {x y : BitVec 64} (i : Fin 8) :
    (x ^^^ y).extractLsb' (8 * i.val) 8 =
      x.extractLsb' (8 * i.val) 8 ^^^ y.extractLsb' (8 * i.val) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hj]

theorem xorWord_read (mem : Arm64.Memory) (src ks dst : Address) (i : Fin 8) :
    (xorWord mem src ks dst).read8 (atByte dst i.val) =
      mem.read8 (atByte src i.val) ^^^ mem.read8 (atByte ks i.val) := by
  unfold atByte xorWord
  rw [← read64_byte _ dst i, readWord_write_same, extract_xor, read64_byte, read64_byte]

def XorWrites (source stream target : Address) (bytes : Nat)
    (before after : Arm64.Memory) : Prop :=
  (∀ i < bytes, after.read8 (atByte target i) =
    before.read8 (atByte source i) ^^^ before.read8 (atByte stream i)) ∧
  (∀ a, bytes ≤ (a - target).toNat → after.cells a = before.cells a)

theorem singleByteWrites (m : Arm64.Memory) (src ks dst : Address) :
    XorWrites src ks dst 1 m (xorByte m src ks dst) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa [atByte] using xorByte_read m src ks dst
  · intro addr away
    apply xorByte_cells
    intro eq
    subst addr
    simp at away

theorem singleWordWrites (m : Arm64.Memory) (src ks dst : Address) :
    XorWrites src ks dst 8 m (xorWord m src ks dst) :=
  ⟨fun i hi => xorWord_read m src ks dst ⟨i,hi⟩,
    fun addr away => xorWord_cells m src ks dst addr away⟩

theorem atByte_add (p : Address) (i j : Nat) : atByte (atByte p i) j = atByte p (i + j) := by
  simp only [atByte, BitVec.ofNat_add, BitVec.add_assoc]

theorem atByte_delta (p : Address) (i : Nat) (fits : i < 2 ^ 64) :
    (atByte p i - p).toNat = i := by
  rw [atByte, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

theorem XorWrites.append {src ks dst : Address} {n k : Nat} {before mid out : Arm64.Memory}
    (head : XorWrites src ks dst n before mid)
    (tail : XorWrites (atByte src n) (atByte ks n) (atByte dst n) k mid out)
    (fits : n + k ≤ 2 ^ 64)
    (sourceOutside : ∀ i < k, n ≤ (atByte src (n + i) - dst).toNat)
    (streamOutside : ∀ i < k, n ≤ (atByte ks (n + i) - dst).toNat) :
    XorWrites src ks dst (n + k) before out := by
  constructor
  · intro i hi
    by_cases leading : i < n
    · have apart : k ≤ (atByte dst i - atByte dst n).toNat := by
        simp only [atByte, bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have im := Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)
        by_cases empty : k = 0
        · omega
        · rw [im, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          omega
      rw [read8_of_cell _ (tail.2 _ apart), head.1 _ leading]
    · let j := i - n
      have within : j < k := by omega
      have eq : n + j = i := by omega
      have one := tail.1 j within
      rw [atByte_add, atByte_add, atByte_add] at one
      have srcSame := read8_of_cell _ (head.2 _ (sourceOutside j within))
      have ksSame := read8_of_cell _ (head.2 _ (streamOutside j within))
      rw [srcSame, ksSame, eq] at one
      exact one
  · intro a away
    have beyond : k ≤ (a - atByte dst n).toNat := by
      by_contra! near
      let j := (a - atByte dst n).toNat
      have bound : n + j < 2 ^ 64 := by omega
      have atAddr : atByte (atByte dst n) j = a := address_reconstruct _ _
      rw [atByte_add] at atAddr
      rw [← atAddr, atByte_delta _ _ bound] at away
      omega
    exact (tail.2 a beyond).trans (head.2 a (by omega))

end Crypto.ChaCha20
