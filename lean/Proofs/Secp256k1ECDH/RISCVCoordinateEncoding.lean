import Proofs.Secp256k1ECDH.RISCVStoreCoordinate

namespace Crypto.Secp256k1.ECDH.RISCV64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.P256.ModAdd (Words B)
open EthLib.Base.ByteOrder (ofBE toBE toBE_ofBE ofBE_eq_foldl foldl_ofBE ofBE_toBE_of_lt)

set_option maxRecDepth 18000
set_option maxHeartbeats 750000

private def blocks (w : Words) : Vector UInt8 32 :=
  ((toBE 8 w.high.toNat ++ toBE 8 w.midHigh.toNat) ++ toBE 8 w.midLow.toNat) ++ toBE 8 w.low.toNat

private theorem append_value (a b : List UInt8) :
    ofBE (a ++ b) = 256 ^ b.length * ofBE a + ofBE b := by
  rw [ofBE_eq_foldl (a ++ b), List.foldl_append, ← ofBE_eq_foldl a, foldl_ofBE]

private theorem blocks_value (w : Words) : blocks w = toBE 32 w.value := by
  have digit (x : Addr) : ofBE (toBE 8 x.toNat).toList = x.toNat :=
    ofBE_toBE_of_lt (show x.toNat < 256 ^ 8 from x.isLt)
  have numeric : ofBE (blocks w).toList = w.value := by
    simp only [blocks, Vector.toList_append, append_value, Vector.length_toList, digit, Words.value, B]
    ring
  rw [← numeric, toBE_ofBE]

theorem store_coordinate_byte (s : CPU) (off : Addr)
    (place : (writeArea s off [17, 16, 15, 14]).Valid) (n : Fin 32) :
    (execute (storeCoordinate off) s).mem.read8 (s.reg 18#5 + off + BitVec.ofNat 64 n.val) =
      ((toBE 32 (scalarWords s).value).get n).toBitVec := by
  have safe : ∀ r : Reg, r ∈ [17, 16, 15, 14] → r ≠ 31#5 := by decide +kernel
  let j : Fin 4 := ⟨n.val / 8, by have := n.isLt; omega⟩
  let i : Fin 8 := ⟨n.val % 8, Nat.mod_lt _ (by decide)⟩
  have addr : n.val = 8 * j.val + i.val := by
    dsimp [j, i]
    omega
  have each := emitWords_byte s off [17, 16, 15, 14] place safe j i
  have lhs : (execute (storeCoordinate off) s).mem.read8 (s.reg 18#5 + off + BitVec.ofNat 64 n.val) =
    ((toBE 8 (s.reg ([17#5, 16#5, 15#5, 14#5] : List Reg)[j.val]).toNat).get i).toBitVec := by
    rw [coordinate_as_words, addr]
    exact each
  rw [lhs, ← blocks_value]
  have index : j.val < 4 := j.isLt
  have inside : n.val < 32 := n.isLt
  have oct : i.val < 8 := i.isLt
  have pick : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  change ((toBE 8 (s.reg ([17#5, 16#5, 15#5, 14#5] : List Reg)[j.val]).toNat)[i.val]).toBitVec =
    ((blocks (scalarWords s))[n.val]).toBitVec
  unfold blocks
  rcases pick with first | second | third | fourth
  · rw [first] at addr
    simp only [first, List.getElem_cons_zero]
    rw [Vector.getElem_append_left (by omega : n.val < 24),
      Vector.getElem_append_left (by omega : n.val < 16), Vector.getElem_append_left (by omega : n.val < 8)]
    simp only [Nat.mul_zero, Nat.zero_add] at addr
    simp only [addr]
    rfl
  · rw [second] at addr
    simp only [second, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [Vector.getElem_append_left (by omega : n.val < 24),
      Vector.getElem_append_left (by omega : n.val < 16),
      Vector.getElem_append_right (by omega : n.val < 16) (by omega : 8 ≤ n.val)]
    simp only [show n.val - 8 = i.val by omega]
    rfl
  · rw [third] at addr
    simp only [third, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [Vector.getElem_append_left (by omega : n.val < 24),
      Vector.getElem_append_right (by omega : n.val < 24) (by omega : 16 ≤ n.val)]
    simp only [show n.val - 16 = i.val by omega]
    rfl
  · rw [fourth] at addr
    simp only [fourth, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [Vector.getElem_append_right inside (by omega : 24 ≤ n.val)]
    simp only [show n.val - 24 = i.val by omega]
    rfl

end Crypto.Secp256k1.ECDH.RISCV64
