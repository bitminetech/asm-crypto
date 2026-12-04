import Reference.KzgFrFromDigest
import Proofs.AES128GHASH.RISCV64.Encoding
import Proofs.ARM64.ImportedPaddingFinish
import Proofs.ModularAdd.LimbArithmetic

namespace Crypto.Kzg.FrFromDigest

open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.P256.ModAdd (Words)
open EthLib.Base.ByteOrder (ofBE ofBE_eq_foldl foldl_ofBE ofBE_lt)
open AES128GHASH.RV64 (octets readBE read_be_ethlib)

abbrev Word := BitVec 64

def digestAt (m : Arm64.Memory) (p : Word) : ScalarBytes :=
  ⟨(octets m p 32).toArray, by simp [octets]⟩

def decodeWord (m : Arm64.Memory) (p : Word) : Word := BitVec.ofNat 64 (ofBE (octets m p 8))

def digestWords (m : Arm64.Memory) (p : Word) : Words :=
  ⟨decodeWord m (p + 24#64), decodeWord m (p + 16#64), decodeWord m (p + 8#64), decodeWord m p⟩

theorem scalar_load_word (m : Arm64.Memory) (p : Word) :
    readBE m p 7 = decodeWord m p := read_be_ethlib m p 7

private theorem octets_split (m : Arm64.Memory) (p : Word) (n k : Nat) :
    octets m p (n + k) = octets m p n ++ octets m (p + BitVec.ofNat 64 n) k := by
  simp only [octets, List.range_add, List.map_append, List.map_map, Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro i _
  have atByte : p + BitVec.ofNat 64 (n + i) = (p + BitVec.ofNat 64 n) + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  simp only [Function.comp_apply, atByte]

private theorem decode_word_nat (m : Arm64.Memory) (p : Word) :
    (decodeWord m p).toNat = ofBE (octets m p 8) := by
  have fits := ofBE_lt (octets m p 8)
  have cap : (octets m p 8).length = 8 := by simp [octets]
  rw [cap] at fits
  exact Nat.mod_eq_of_lt fits

private theorem ofBE_append (head tail : List UInt8) :
    ofBE (head ++ tail) = 256 ^ tail.length * ofBE head + ofBE tail := by
  rw [ofBE_eq_foldl (head ++ tail), List.foldl_append, ← ofBE_eq_foldl head, foldl_ofBE]

theorem digest_words_value (m : Arm64.Memory) (p : Word) :
    (digestWords m p).value = digestValue (digestAt m p) := by
  have blocks : octets m p 32 =
      ((octets m p 8 ++ octets m (p + 8#64) 8) ++ octets m (p + 16#64) 8) ++ octets m (p + 24#64) 8 := by
    rw [show 32 = 24 + 8 by decide, octets_split, show 24 = 16 + 8 by decide, octets_split,
      show 16 = 8 + 8 by decide, octets_split]
  simp only [digestWords, Words.value, Crypto.P256.ModAdd.B, decode_word_nat, digestValue, digestAt,
    Vector.toList_mk, List.toList_toArray, blocks, ofBE_append]
  have octet_count (q : Word) : (octets m q 8).length = 8 := by simp [octets]
  simp only [octet_count]
  ring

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

end Crypto.Kzg.FrFromDigest
