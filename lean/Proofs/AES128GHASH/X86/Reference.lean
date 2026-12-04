import Proofs.AES128GHASH.X86.Encoding
import Proofs.AES128GHASH.X86.FullLoop
import Proofs.AES128GHASH.RISCV64.Message

namespace AES128GHASH.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open EthLib.Base.ByteOrder (ofBE)

def message (m : Mem) (p : Val) (length : Nat) : ByteArray :=
  AES128GHASH.RV64.message (byteView m) p length

theorem message_size (m : Mem) (p : Val) (length : Nat) : (message m p length).size = length :=
  AES128GHASH.RV64.message_size _ _ _

theorem message_byte (m : Mem) (p : Val) (length i : Nat) (inside : i < (message m p length).size) :
    (message m p length)[i] = bytesAt m p i := by
  unfold message bytesAt
  exact (AES128GHASH.RV64.message_byte _ _ _ _ inside).trans (by rw [byteView_read])

private theorem full_words_byte_view (m : Mem) (p : Val) :
    (limbsAt m p).pack = (AES128GHASH.RV64.fullWords (byteView m) p).pack := by
  rw [limbsAt_bytes]
  have encoded := AES128GHASH.RV64.read_full_block (byteView m) p 16 0 (by decide)
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at encoded
  rw [encoded]
  change blockOfBytes (bytesAt m p ∘ Fin.val) = ethPaddedBlock (message m p 16) 0
  unfold blockOfBytes ethPaddedBlock paddedBytes
  congr 2

private theorem blocks_agree (m : Mem) (p : Val) (y h : Block) (n : Nat) :
    fullBlocksValue m p y h n = AES128GHASH.RV64.fullBlocksValue (byteView m) p y h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fullBlocksValue, AES128GHASH.RV64.fullBlocksValue, ih, full_words_byte_view]

theorem reference_split (m : Mem) (p : Val) (length : Nat) (y h : Block) :
    let n := length / 16
    let rem := length % 16
    let complete := fullBlocksValue m p y h n
    ethUpdate y h (message m p length) =
      if rem = 0 then complete
      else mul (complete ^^^ ethPaddedBlock (message m p length) (16 * n)) h := by
  dsimp only
  rw [blocks_agree]
  exact AES128GHASH.RV64.update_reference_split _ _ _ _ _

theorem padded_reference (m : Mem) (p : Val) (length n rem : Nat) (split : length = 16 * n + rem)
    (prepared : Mem) (scratch : Val)
    (bytes : ∀ i < 16, prepared.read (scratch + BitVec.ofNat 64 i) =
      if i < rem then m.read (p + BitVec.ofNat 64 (16 * n + i)) else 0#8) :
    (limbsAt prepared scratch).pack = ethPaddedBlock (message m p length) (16 * n) := by
  rw [limbsAt_bytes]
  unfold blockOfBytes ethPaddedBlock paddedBytes
  congr 2
  apply List.ext_getElem
  · simp
  intro i hi hj
  have within : i < 16 := by simpa using hi
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, bytesAt, bytes i within]
  by_cases data : i < rem
  · have loaded : 16 * n + i < (message m p length).size := by rw [message_size, split]; omega
    rw [if_pos data, getElem?_pos (message m p length) (16 * n + i) loaded, Option.getD_some, message_byte]
    rfl
  · have beyond : ¬16 * n + i < (message m p length).size := by rw [message_size, split]; omega
    rw [if_neg data, getElem?_neg (message m p length) (16 * n + i) beyond, Option.getD_none]
    rfl

#print axioms reference_split
#print axioms padded_reference
end AES128GHASH.X86_64
