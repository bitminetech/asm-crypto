import Reference.BlsFpFromBytes64
import Proofs.ARM64.ImportedPaddingFinish
import Proofs.ChaCha20.KernelBV
import Proofs.BlsFpNeg.Limbs

namespace Crypto.BlsFpFromBytes64

open Crypto.BlsFpNeg (Words)
open EthLib.Base.ByteOrder (ofBE ofBE_eq_foldl foldl_ofBE ofBE_lt)

abbrev Word := BitVec 64

def octets (m : Arm64.Memory) (p : Word) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i))

def decodeWord (m : Arm64.Memory) (p : Word) : Word := BitVec.ofNat 64 (ofBE (octets m p 8))

def inputAt (m : Arm64.Memory) (p : Word) : ByteArray :=
  ⟨(octets m p 64).toArray⟩

def lowWords (m : Arm64.Memory) (p : Word) : Words :=
  ⟨decodeWord m (p + 56#64), decodeWord m (p + 48#64),
    decodeWord m (p + 40#64), decodeWord m (p + 32#64),
    decodeWord m (p + 24#64), decodeWord m (p + 16#64)⟩

def highWords (m : Arm64.Memory) (p : Word) : Words :=
  ⟨decodeWord m (p + 8#64), decodeWord m p, 0#64, 0#64, 0#64, 0#64⟩

private theorem octets_split (m : Arm64.Memory) (p : Word) (n k : Nat) :
    octets m p (n + k) = octets m p n ++ octets m (p + BitVec.ofNat 64 n) k := by
  simp only [octets, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

private theorem decode_word_nat (m : Arm64.Memory) (p : Word) :
    (decodeWord m p).toNat = ofBE (octets m p 8) := by
  have fits := ofBE_lt (octets m p 8)
  have cap : (octets m p 8).length = 8 := by simp [octets]
  rw [cap] at fits
  exact Nat.mod_eq_of_lt fits

private theorem append_word (m : Arm64.Memory) (p : Word) (head : List UInt8) :
    ofBE (head ++ octets m p 8) = 2 ^ 64 * ofBE head + (decodeWord m p).toNat := by
  rw [ofBE_eq_foldl (head ++ octets m p 8), List.foldl_append, ← ofBE_eq_foldl head, foldl_ofBE,
    decode_word_nat]
  have cap : (octets m p 8).length = 8 := by simp [octets]
  rw [cap]
  rfl

private theorem high_value (m : Arm64.Memory) (p : Word) :
    (highWords m p).value = ofBE (octets m p 16) := by
  rw [show 16 = 8 + 8 by decide, octets_split, append_word, ← decode_word_nat]
  simp only [highWords, Words.value, Crypto.X25519.Add.B, BitVec.toNat_zero, Nat.mul_zero,
    Nat.add_zero, Nat.reducePow]
  omega

private theorem low_value (m : Arm64.Memory) (p : Word) :
    (lowWords m p).value = ofBE (octets m (p + 16#64) 48) := by
  rw [show 48 = 40 + 8 by decide, octets_split, append_word,
    show 40 = 32 + 8 by decide, octets_split, append_word,
    show 32 = 24 + 8 by decide, octets_split, append_word,
    show 24 = 16 + 8 by decide, octets_split, append_word,
    show 16 = 8 + 8 by decide, octets_split, append_word,
    ← decode_word_nat]
  simp only [lowWords, Words.value, Crypto.X25519.Add.B, BitVec.add_assoc, Nat.reducePow, Nat.reduceAdd,
    BitVec.reduceAdd]
  omega

theorem words_correct (m : Arm64.Memory) (p : Word) :
    combine (lowWords m p).value (highWords m p).value = representative (reference (inputAt m p)) := by
  rw [low_value, high_value]
  apply equal_of_split _ (octets m p 16) (octets m (p + 16#64) 48)
  · simp only [inputAt, List.toList_toArray]
    exact octets_split m p 16 48
  · simp [octets]

private theorem bit_append_value {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = 2 ^ n * a.toNat + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq, Nat.mul_comm a.toNat]

private theorem reverse_octets (a b c d e f g h : BitVec 8) :
    Arm64.rev64 (h ++ g ++ f ++ e ++ d ++ c ++ b ++ a) = a ++ b ++ c ++ d ++ e ++ f ++ g ++ h := by
  unfold Arm64.rev64
  bv_kernel

set_option maxRecDepth 12000 in
theorem reverse_load_word (m : Arm64.Memory) (p : Word) :
    Arm64.rev64 (m.read64 p) = decodeWord m p := by
  apply BitVec.eq_of_toNat_eq
  rw [decode_word_nat, Arm64.Memory.read64, reverse_octets, ofBE_eq_foldl]
  simp only [octets, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
    UInt8.toNat_ofBitVec, bit_append_value, BitVec.add_zero]
  ring

end Crypto.BlsFpFromBytes64
