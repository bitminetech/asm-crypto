import Proofs.BlsXmd.Stream

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace Crypto.BlsXmd

open EthLib.Cryptography.Bls (BlsError)
open EthLib.Cryptography.Bls.HashToCurve (expandMessageXmd i2osp strxor oversizeDstPrefix)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

theorem counter_encoding (n : Nat) : i2osp n 1 = ByteArray.mk #[UInt8.ofNat n] := by
  rfl

theorem length_encoding (n : Nat) :
    i2osp n 2 = ByteArray.mk #[UInt8.ofNat (n/256),UInt8.ofNat n] := by
  rfl

theorem high_byte (n : BitVec 64) :
    ((n >>> 8).extractLsb' 0 8) = (UInt8.ofNat (n.toNat / 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat,BitVec.toNat_ushiftRight,UInt8.toBitVec_ofNat',
    BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one]

theorem low_byte (n : BitVec 64) :
    n.extractLsb' 0 8 = (UInt8.ofNat n.toNat).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat,UInt8.toBitVec_ofNat',BitVec.toNat_ofNat,Nat.shiftRight_zero]

theorem suffix_bytes (dst : ByteArray) :
    tagged dst = tag dst ++ ByteArray.mk #[UInt8.ofNat (tag dst).size] := by
  rw [tagged,counter_encoding]

theorem seed_bytes (m d : ByteArray) (n : Nat) :
    seedInput m d n = ByteArray.mk (Array.replicate 64 0) ++ m ++
      ByteArray.mk #[UInt8.ofNat (n/256),UInt8.ofNat n,0] ++ tagged d := by
  rw [seedInput,length_encoding,counter_encoding,ByteArray.append_assoc
    (c := ByteArray.mk #[UInt8.ofNat 0])]
  rfl

theorem xor_byte (a b : ByteArray) (i : Nat)
    (ha : i < a.size) (hb : i < b.size) (h : i < (strxor a b).size) :
    (strxor a b)[i].toBitVec = a[i].toBitVec ^^^ b[i].toBitVec := by
  change (Array.zipWith (· ^^^ ·) a.data b.data)[i].toBitVec = _
  rw [Array.getElem_zipWith]
  rfl

/-- A little-endian machine word at one of the four digest offsets. -/
def WordAt (bytes : ByteArray) (pos : Nat) (word : BitVec 64) : Prop :=
  ∀ (i : Nat) (_ : i < 8), ∃ h : pos+i < bytes.size,
    word.extractLsb' (8*i) 8 = bytes[pos+i].toBitVec

theorem xor_word {a b : ByteArray} {pos : Nat} {x y : BitVec 64}
    (left : WordAt a pos x) (right : WordAt b pos y) :
    WordAt (strxor a b) pos (x ^^^ y) := by
  intro i hi
  obtain ⟨ha,hx⟩ := left i hi
  obtain ⟨hb,hy⟩ := right i hi
  have fits : pos+i < (strxor a b).size := by rw [xor_size];omega
  refine ⟨fits,?_⟩
  rw [BitVec.extractLsb'_xor,hx,hy,xor_byte a b _ ha hb]

theorem previous_size {seed : ByteArray} (h : seed.size = 32) (suffix : ByteArray) (i : Nat) :
    (previous seed suffix i).size = 32 := by
  cases i with
  | zero => exact h
  | succ i => rw [previous,xor_size,h,chunk,prev_size];rfl

theorem xor_next {seed suffix : ByteArray} {i pos : Nat} {x y : BitVec 64}
    (left : WordAt seed pos x) (right : WordAt (sha (preimage seed suffix i)) pos y) :
    WordAt (previous seed suffix (i+1)) pos (x ^^^ y) := by
  rw [previous,chunk_hash]
  exact xor_word left right

#print axioms counter_encoding
#print axioms length_encoding
#print axioms high_byte
#print axioms low_byte
#print axioms suffix_bytes
#print axioms seed_bytes
#print axioms xor_byte
#print axioms xor_word
#print axioms previous_size
#print axioms xor_next

end Crypto.BlsXmd
