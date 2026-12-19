import Proofs.Secp256k1Sign.Exit
import Proofs.Secp256k1PublicKey.OutputWord
import Proofs.HMACSHA256.ARM64Memory
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Secp256k1.Sign

open Arm64
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.Secp256k1.PublicKey.ARM64 (outputWord)
open Crypto.Kzg.CellChallenge (word_big_endian)
open EthLib.Base.ByteOrder (toBE ofBE toBE_ofBE ofBE_toBE_of_lt ofBE_eq_foldl foldl_ofBE)
open EthLib.Cryptography.Rfc6979 (int2octets)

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

theorem emitted_byte (m : Memory) (p : BitVec 64) (q : Words) (n : Fin 32) :
    (writeWords m p (outputWord q) 4).read8 (p + BitVec.ofNat 64 n.val) =
      ((toBE 32 q.value).get n).toBitVec := by
  let j : Fin 4 := ⟨n.val / 8, by have := n.isLt; omega⟩
  let i : Fin 8 := ⟨n.val % 8, Nat.mod_lt _ (by decide)⟩
  have addr : n.val = 8 * j.val + i.val := by dsimp [j,i]; omega
  rw [← blocks_value]
  have bytes := writeWords_byte m p (outputWord q) 4 j.val i j.isLt (by decide)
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


structure Emitted (m t : Memory) (p : BitVec 64) (q : Words) : Prop where
  byte : ∀ n : Fin 32, t.read8 (p + BitVec.ofNat 64 n.val) = ((toBE 32 q.value).get n).toBitVec
  outside : ∀ a : BitVec 64, 32 ≤ (a - p).toNat → t.cells a = m.cells a
  perm : ∀ a, t.perm a = m.perm a

theorem emitted_words (m : Memory) (p : BitVec 64) (q : Words) :
    Emitted m (writeWords m p (outputWord q) 4) p q :=
  ⟨emitted_byte m p q,writeWords_outside m p (outputWord q) 4,by intro a; simp⟩

theorem signature_outside {m t u : Memory} {p : BitVec 64} {x y : Words}
    (a : Emitted m t p x) (b : Emitted t u (p + 32#64) y)
    (q : BitVec 64) (away : 64 ≤ (q - p).toNat) : u.cells q = m.cells q := by
  rw [b.outside q (by bv_omega),a.outside q (by omega)]

theorem signature_byte {m t u : Memory} {p : BitVec 64} {x y : Words}
    (a : Emitted m t p x) (b : Emitted t u (p + 32#64) y) (i : Fin 64) :
    u.read8 (p + BitVec.ofNat 64 i.val) =
      ((int2octets x.value ++ int2octets y.value).data[i.val]'(by
        simp [int2octets])).toBitVec := by
  have hi := i.isLt
  simp only [int2octets,ByteArray.data_append]
  by_cases h : i.val < 32
  · have small : (BitVec.ofNat 64 i.val).toNat < 32 := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact h
    rw [Array.getElem_append_left (by simpa)]
    have same := b.outside (p + BitVec.ofNat 64 i.val) (by bv_omega)
    have eq : u.read8 (p + BitVec.ofNat 64 i.val) = t.read8 (p + BitVec.ofNat 64 i.val) := by
      simp only [Memory.read8,same]
    exact eq.trans (a.byte ⟨i.val,h⟩)
  · rw [Array.getElem_append_right (by simpa using Nat.le_of_not_lt h)]
    have off : p + BitVec.ofNat 64 i.val = p + 32#64 + BitVec.ofNat 64 (i.val - 32) := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
    rw [off]
    simp only [Vector.size_toArray]
    exact b.byte ⟨i.val - 32,by omega⟩

end Crypto.Secp256k1.Sign
