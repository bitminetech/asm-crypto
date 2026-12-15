import Proofs.Secp256k1ECDH.X86SerializeMemory

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.ARM64 (writeWords_byte)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Secp256k1.PublicKey.ARM64 (outputWord)
open Crypto.Kzg.CellChallenge (word_big_endian)
open EthLib.Base.ByteOrder (toBE ofBE toBE_ofBE ofBE_toBE_of_lt ofBE_eq_foldl foldl_ofBE)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

private def blocks (w : Words) : Vector UInt8 32 :=
  ((toBE 8 w.high.toNat ++ toBE 8 w.midHigh.toNat) ++ toBE 8 w.midLow.toNat) ++ toBE 8 w.low.toNat

private theorem append_value (a b : List UInt8) :
    ofBE (a ++ b) = 256 ^ b.length * ofBE a + ofBE b := by
  rw [ofBE_eq_foldl (a ++ b), List.foldl_append, ← ofBE_eq_foldl a, foldl_ofBE]

private theorem blocks_value (w : Words) : blocks w = toBE 32 w.value := by
  have digit (x : BitVec 64) : ofBE (toBE 8 x.toNat).toList = x.toNat :=
    ofBE_toBE_of_lt (show x.toNat < 256 ^ 8 from x.isLt)
  have numeric : ofBE (blocks w).toList = w.value := by
    simp only [blocks, Vector.toList_append, append_value, Vector.length_toList, digit, Words.value,
      Crypto.P256.ModAdd.B]
    ring
  rw [← numeric, toBE_ofBE]

/-- Each emitted coordinate byte is the corresponding 32-byte big-endian digit. -/
theorem coordinate_memory_byte (s : Cpu) (off : Nat) (n : Fin 32) :
    (coordinateMemory s off).read (s.regs.get .rbp + BitVec.ofNat 64 off + BitVec.ofNat 64 n.val) =
      ((toBE 32 (limbs s).value).get n).toBitVec := by
  let q := limbs s
  let j : Fin 4 := ⟨n.val / 8, by have := n.isLt; omega⟩
  let i : Fin 8 := ⟨n.val % 8, Nat.mod_lt _ (by decide)⟩
  have addr : n.val = 8 * j.val + i.val := by dsimp [j,i]; omega
  rw [← Crypto.X86_64.byteView_read, coordinate_memory_view, ← blocks_value]
  have bytes := writeWords_byte (byteView s.mem) (s.regs.get .rbp + BitVec.ofNat 64 off) (outputWord q) 4 j.val i j.isLt (by decide)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← addr] at bytes
  rw [bytes]
  change (outputWord q j.val).extractLsb' (8 * i.val) 8 = (blocks q)[n.val].toBitVec
  have fits := j.isLt
  have nFits := n.isLt
  have iFits := i.isLt
  have choices : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  unfold blocks
  rcases choices with first | second | third | fourth
  · rw [first] at addr ⊢
    rw [Vector.getElem_append_left (by omega : n.val < 24),
      Vector.getElem_append_left (by omega : n.val < 16), Vector.getElem_append_left (by omega : n.val < 8)]
    simp only [Nat.mul_zero, Nat.zero_add] at addr
    simp only [addr]
    exact word_big_endian _ i
  · rw [second] at addr ⊢
    rw [Vector.getElem_append_left (by omega : n.val < 24), Vector.getElem_append_left (by omega : n.val < 16),
      Vector.getElem_append_right (by omega : n.val < 16) (by omega : 8 ≤ n.val)]
    simp only [show n.val - 8 = i.val by omega]
    exact word_big_endian _ i
  · rw [third] at addr ⊢
    rw [Vector.getElem_append_left (by omega : n.val < 24),
      Vector.getElem_append_right (by omega : n.val < 24) (by omega : 16 ≤ n.val)]
    simp only [show n.val - 16 = i.val by omega]
    exact word_big_endian _ i
  · rw [fourth] at addr ⊢
    rw [Vector.getElem_append_right nFits (by omega : 24 ≤ n.val)]
    simp only [show n.val - 24 = i.val by omega]
    exact word_big_endian _ i

end Crypto.Secp256k1.ECDH.X86_64
