import Proofs.ChaCha20.KernelBV
import Proofs.ARM64.ImportedExit
import Proofs.ARM64.ImportedMemoryRange
import Proofs.ChaCha20.Stream

namespace Crypto.ChaCha20

open Crypto.ARM64.Imported
open EthLib.Base (uint32OfBytes uint32Byte)
open EthLib.Cryptography.ChaCha20Poly1305 (State initialState serializeState)

abbrev Address := BitVec 64

def wordAddress (base : Address) (i : Nat) : Address :=
  base + BitVec.ofNat 64 (4 * i)

def readBytes (mem : Arm64.Memory) (base : Address) (n : Nat) : Vector UInt8 n :=
  Vector.ofFn fun i => UInt8.ofBitVec (mem.read8 (base + BitVec.ofNat 64 i.val))

def storeWords (base : Address) (words : Nat → BitVec 32) (mem : Arm64.Memory) :
    Nat → Arm64.Memory
  | 0 => mem
  | n + 1 => (storeWords base words mem n).write32 (wordAddress base n) (words n)

@[simp] theorem storeWords_canWrite (base : Address) (words : Nat → BitVec 32) (mem : Arm64.Memory)
    (n : Nat) (addr : Address) (width : Nat) :
    (storeWords base words mem n).canWrite addr width = mem.canWrite addr width := by
  induction n <;> simp_all [storeWords]

theorem storeWords_canRead (base : Address) (words : Nat → BitVec 32) (mem : Arm64.Memory)
    (n : Nat) (addr : Address) (width : Nat) (before : mem.canRead addr width = true) :
    (storeWords base words mem n).canRead addr width = true := by
  induction n with
  | zero => exact before
  | succ n ih =>
    exact canRead_write32 _ _ _ _ _ ih

private theorem outsideWord {base addr : Address} {n : Nat}
    (away : 4 * (n + 1) ≤ (addr - base).toNat) :
    4 ≤ (addr - wordAddress base n).toNat := by
  by_contra! near
  let k := (addr - wordAddress base n).toNat
  have inside : k < 4 := near
  have atByte : wordAddress base n + BitVec.ofNat 64 k = addr :=
    address_reconstruct _ _
  have within : 4 * n + k < 2 ^ 64 := by omega
  rw [← atByte, wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within] at away
  omega

theorem storeWords_outside (base : Address) (words : Nat → BitVec 32) (mem : Arm64.Memory)
    (n : Nat) (fits : 4 * n ≤ 2 ^ 64) (addr : Address)
    (away : 4 * n ≤ (addr - base).toNat) :
    (storeWords base words mem n).cells addr = mem.cells addr := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [storeWords, write32_cells_outside _ _ _ _ (outsideWord away),
      ih (by omega) (by omega)]

theorem storeWords_read (base : Address) (words : Nat → BitVec 32) (mem : Arm64.Memory)
    (n : Nat) (fits : 4 * n ≤ 2 ^ 64) (i : Nat) (inside : i < n) :
    (storeWords base words mem n).read32 (wordAddress base i) = words i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : i = n
    · subst i
      exact read32_write32 _ _ _
    · have before : i < n := by omega
      rw [storeWords, read32_write32_outside, ih (by omega) before]
      intro k
      have hk := k.isLt
      have bounded : 4 * (n - i) < 2 ^ 64 := by omega
      have delta : wordAddress base i + BitVec.ofNat 64 k.val - wordAddress base n =
          BitVec.ofNat 64 k.val - BitVec.ofNat 64 (4 * (n - i)) := by
        have eq : 4 * n = 4 * i + 4 * (n - i) := by omega
        rw [wordAddress, wordAddress, eq, BitVec.ofNat_add, ← BitVec.add_assoc, bv_add_sub_add_left]
      rw [delta, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), Nat.mod_eq_of_lt bounded]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

private theorem uint32Byte_extract (w : UInt32) (i : Fin 4) :
    (uint32Byte w i.val).toBitVec = w.toBitVec.extractLsb' (8 * i.val) 8 := by
  rcases i with ⟨i, hi⟩
  interval_cases i
  · change ((w.toBitVec >>> (0 : Nat)).setWidth 8) = w.toBitVec.extractLsb' 0 8
    bv_kernel
  · change ((w.toBitVec >>> (8 : Nat)).setWidth 8) = w.toBitVec.extractLsb' 8 8
    bv_kernel
  · change ((w.toBitVec >>> (16 : Nat)).setWidth 8) = w.toBitVec.extractLsb' 16 8
    bv_kernel
  · change ((w.toBitVec >>> (24 : Nat)).setWidth 8) = w.toBitVec.extractLsb' 24 8
    bv_kernel

theorem read_serialized (mem : Arm64.Memory) (base : Address) (words : State)
    (values : ∀ i : Fin 16, mem.read32 (wordAddress base i.val) = words[i].toBitVec) :
    readBytes mem base 64 = serializeState words := by
  apply Vector.ext
  intro i hi
  let w : Fin 16 := ⟨i / 4, by omega⟩
  let b : Fin 4 := ⟨i % 4, by omega⟩
  have offset : wordAddress base w.val + BitVec.ofNat 64 b.val = base + BitVec.ofNat 64 i := by
    simp only [wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add, w, b]
    congr 2
    omega
  apply UInt8.toBitVec_inj.mp
  simp only [readBytes, serializeState, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
  change mem.read8 (base + BitVec.ofNat 64 i) = (uint32Byte words[w] b.val).toBitVec
  rw [uint32Byte_extract, ← values w, read32_byte, offset]

private theorem uint32OfBytes_append (a b c d : BitVec 8) :
    (uint32OfBytes (UInt8.ofBitVec a) (UInt8.ofBitVec b) (UInt8.ofBitVec c)
      (UInt8.ofBitVec d)).toBitVec = d ++ c ++ b ++ a := by
  change a.setWidth 32 ||| (b.setWidth 32 <<< (8 : Nat)) ||| (c.setWidth 32 <<< (16 : Nat)) |||
    (d.setWidth 32 <<< (24 : Nat)) = d ++ c ++ b ++ a
  have packed : (d ++ c ++ b ++ a).setWidth 32 =
      (d.setWidth 32 <<< (24 : Nat)) ||| (c.setWidth 32 <<< (16 : Nat)) |||
        (b.setWidth 32 <<< (8 : Nat)) ||| a.setWidth 32 :=
    BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or
  rw [BitVec.setWidth_eq] at packed
  rw [packed]
  generalize a.setWidth 32 = lo
  generalize (b.setWidth 32 <<< (8 : Nat)) = loMid
  generalize (c.setWidth 32 <<< (16 : Nat)) = hiMid
  generalize (d.setWidth 32 <<< (24 : Nat)) = hi
  rw [BitVec.or_comm (lo ||| loMid ||| hiMid) hi, BitVec.or_comm (lo ||| loMid) hiMid,
    BitVec.or_comm lo loMid]
  simp only [← BitVec.or_assoc]

theorem read_word (mem : Arm64.Memory) (base : Address) (n : Nat) (i : Nat)
    (readable : 4 * i + 3 < n) :
    let bytes := readBytes mem base n
    UInt32.ofBitVec (mem.read32 (wordAddress base i)) =
      uint32OfBytes bytes[4 * i] bytes[4 * i + 1] bytes[4 * i + 2] bytes[4 * i + 3] := by
  apply UInt32.toBitVec_inj.mp
  simp only [readBytes, Vector.getElem_ofFn, uint32OfBytes_append,
    wordAddress, Arm64.Memory.read32, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_zero]

def readInitialWords (mem : Arm64.Memory) (key nonce : Address) (counter : BitVec 32) : State :=
  let k (i : Nat) := UInt32.ofBitVec (mem.read32 (key + BitVec.ofNat 64 (4 * i)))
  let n (i : Nat) := UInt32.ofBitVec (mem.read32 (nonce + BitVec.ofNat 64 (4 * i)))
  #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
    k 0, k 1, k 2, k 3, k 4, k 5, k 6, k 7, UInt32.ofBitVec counter, n 0, n 1, n 2]

theorem read_initial (mem : Arm64.Memory) (k n : Address) (c : BitVec 32) :
    readInitialWords mem k n c = initialState (readBytes mem k 32) (UInt32.ofBitVec c) (readBytes mem n 12) := by
  have k0 := read_word mem k 32 0 (by decide)
  have k1 := read_word mem k 32 1 (by decide)
  have k2 := read_word mem k 32 2 (by decide)
  have k3 := read_word mem k 32 3 (by decide)
  have k4 := read_word mem k 32 4 (by decide)
  have k5 := read_word mem k 32 5 (by decide)
  have k6 := read_word mem k 32 6 (by decide)
  have k7 := read_word mem k 32 7 (by decide)
  have n0 := read_word mem n 12 0 (by decide)
  have n1 := read_word mem n 12 1 (by decide)
  have n2 := read_word mem n 12 2 (by decide)
  simp only [wordAddress] at k0 k1 k2 k3 k4 k5 k6 k7 n0 n1 n2
  simp only [readInitialWords, k0, k1, k2, k3, k4, k5, k6, k7, n0, n1, n2]
  rfl

end Crypto.ChaCha20
