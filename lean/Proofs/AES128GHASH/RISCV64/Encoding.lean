import Proofs.AES128GHASH.RISCV64.LoadBE
import Reference.AES128GHASH
import Proofs.ChaCha20.KernelBV

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr Memory)
open EthLib.Base.ByteOrder (ofBE ofBE_eq_foldl)

private theorem append_byte (a : BitVec 64) (b : BitVec 8) :
    (a <<< 8) ||| b.zeroExtend 64 = BitVec.append (a.setWidth 56) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bits : (BitVec.append (a.setWidth 56) b).getLsbD i =
      if i < 8 then b.getLsbD i else (a.setWidth 56).getLsbD (i - 8) := BitVec.getLsbD_append
  rw [bits]
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft]
  by_cases low : i < 8
  · simp [low, hi]
  · have high : i - 8 < 56 := by omega
    simp [low, hi, high, BitVec.getLsbD_of_ge b i (by omega : 8 ≤ i)]

private theorem append_byte_ofNat (a : Nat) (b : BitVec 8) :
    (BitVec.ofNat 64 a <<< 8) ||| b.zeroExtend 64 =
      BitVec.ofNat 64 (256 * a + b.toNat) := by
  rw [append_byte]
  apply BitVec.eq_of_toNat_eq
  change (((BitVec.ofNat 64 a).setWidth 56) ++ b).toNat = _
  simp only [BitVec.toNat_append, BitVec.setWidth_ofNat_of_le (by decide : 56 ≤ 64),
    BitVec.toNat_ofNat]
  rw [← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]
  omega

def octets (m : Memory) (p : Addr) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i))

theorem read_be_ethlib (m : Memory) (p : Addr) (n : Nat) :
    readBE m p n = BitVec.ofNat 64 (ofBE (octets m p (n + 1))) := by
  induction n with
  | zero =>
    rw [ofBE_eq_foldl]
    simp [readBE, octets, AES128GHASH.RV64.loadByte]
  | succ n ih =>
    unfold readBE
    rw [ih]
    have extend : octets m p (n + 1 + 1) =
        octets m p (n + 1) ++ [UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 (n + 1)))] := by
      simp only [octets, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [extend]
    conv_rhs => rw [ofBE_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ofBE_eq_foldl]
    exact append_byte_ofNat _ _

#print axioms read_be_ethlib
end AES128GHASH.RV64
