import Models.BlsG2MulInfinity
import Proofs.BlsG2Add.Selection
import Proofs.BlsG2Double.Representation

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.BlsG2Double (pointValue coordinates)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (G2 G1)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def infinityWord (i : Nat) : BitVec 64 :=
  match i with
  | 0 | 12 => 0x760900000002fffd#64
  | 1 | 13 => 0xebf4000bc40c0002#64
  | 2 | 14 => 0x5f48985753c758ba#64
  | 3 | 15 => 0x77ce585370525745#64
  | 4 | 16 => 0x5c071a97a256ec6d#64
  | 5 | 17 => 0x15f65ec3fa80e493#64
  | _ => 0#64

def InfinityLoaded (m : Arm64.Memory) (base : BitVec 64) : Prop :=
  ∀ i < 36, m.read64 (base + BitVec.ofNat 64 (8 * i)) = infinityWord i

def infinityByte (i : Nat) : BitVec 8 :=
  (infinityWord (i / 8)).extractLsb' (8 * (i % 8)) 8

theorem infinity_model_exact :
    ∀ i : Fin 288, (Crypto.BlsG2MulProfileImage.riscvInfinityBytes[i.val]!).toBitVec =
      infinityByte i.val := by decide +kernel

def InfinityBytesLoaded (m : Arm64.Memory) (base : BitVec 64) : Prop :=
  ∀ i < 288, m.read8 (base + BitVec.ofNat 64 i) = infinityByte i

def InfinityModelLoaded (m : Arm64.Memory) (base : BitVec 64) : Prop :=
  ∀ i : Fin 288, m.read8 (base + BitVec.ofNat 64 i.val) =
    (Crypto.BlsG2MulProfileImage.riscvInfinityBytes[i.val]!).toBitVec

theorem infinity_bytes_of_model (m : Arm64.Memory) (base : BitVec 64)
    (loaded : InfinityModelLoaded m base) : InfinityBytesLoaded m base := by
  intro i hi
  exact (loaded ⟨i, hi⟩).trans (infinity_model_exact ⟨i, hi⟩)

theorem infinity_words_of_bytes (m : Arm64.Memory) (base : BitVec 64)
    (loaded : InfinityBytesLoaded m base) : InfinityLoaded m base := by
  intro i hi
  have h0 := loaded (8*i+0) (by omega)
  have h1 := loaded (8*i+1) (by omega)
  have h2 := loaded (8*i+2) (by omega)
  have h3 := loaded (8*i+3) (by omega)
  have h4 := loaded (8*i+4) (by omega)
  have h5 := loaded (8*i+5) (by omega)
  have h6 := loaded (8*i+6) (by omega)
  have h7 := loaded (8*i+7) (by omega)
  have hd (j : Nat) (hj : j < 8) : (8*i+j)/8 = i := by omega
  have hm (j : Nat) (hj : j < 8) : (8*i+j)%8 = j := by omega
  have hd0 : 8*i/8 = i := by omega
  have hm0 : 8*i%8 = 0 := by omega
  simp only [Nat.add_zero, infinityByte, hd0, hm0] at h0
  simp only [infinityByte, hd 1 (by decide), hm 1 (by decide), Nat.add_zero] at h1
  simp only [infinityByte, hd 2 (by decide), hm 2 (by decide), Nat.add_zero] at h2
  simp only [infinityByte, hd 3 (by decide), hm 3 (by decide), Nat.add_zero] at h3
  simp only [infinityByte, hd 4 (by decide), hm 4 (by decide), Nat.add_zero] at h4
  simp only [infinityByte, hd 5 (by decide), hm 5 (by decide), Nat.add_zero] at h5
  simp only [infinityByte, hd 6 (by decide), hm 6 (by decide), Nat.add_zero] at h6
  simp only [infinityByte, hd 7 (by decide), hm 7 (by decide), Nat.add_zero] at h7
  simp only [Arm64.Memory.read64, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]
  rw [h7, h6, h5, h4, h3, h2, h1, h0]
  clear h0 h1 h2 h3 h4 h5 h6 h7 loaded hd hm hd0 hm0
  generalize infinityWord i = w
  bv_decide

#print axioms infinity_model_exact
#print axioms infinity_words_of_bytes
theorem infinity_point (m : Arm64.Memory) (base : BitVec 64)
    (loaded : InfinityLoaded m base) :
    pointValue m base = coordinates (G1.zero : G2) := by
  rw [BlsG2Add.infinity_coordinates]
  have h0 := loaded 0 (by decide)
  have h1 := loaded 1 (by decide)
  have h2 := loaded 2 (by decide)
  have h3 := loaded 3 (by decide)
  have h4 := loaded 4 (by decide)
  have h5 := loaded 5 (by decide)
  have h6 := loaded 6 (by decide)
  have h7 := loaded 7 (by decide)
  have h8 := loaded 8 (by decide)
  have h9 := loaded 9 (by decide)
  have h10 := loaded 10 (by decide)
  have h11 := loaded 11 (by decide)
  have h12 := loaded 12 (by decide)
  have h13 := loaded 13 (by decide)
  have h14 := loaded 14 (by decide)
  have h15 := loaded 15 (by decide)
  have h16 := loaded 16 (by decide)
  have h17 := loaded 17 (by decide)
  have h18 := loaded 18 (by decide)
  have h19 := loaded 19 (by decide)
  have h20 := loaded 20 (by decide)
  have h21 := loaded 21 (by decide)
  have h22 := loaded 22 (by decide)
  have h23 := loaded 23 (by decide)
  have h24 := loaded 24 (by decide)
  have h25 := loaded 25 (by decide)
  have h26 := loaded 26 (by decide)
  have h27 := loaded 27 (by decide)
  have h28 := loaded 28 (by decide)
  have h29 := loaded 29 (by decide)
  have h30 := loaded 30 (by decide)
  have h31 := loaded 31 (by decide)
  have h32 := loaded 32 (by decide)
  have h33 := loaded 33 (by decide)
  have h34 := loaded 34 (by decide)
  have h35 := loaded 35 (by decide)
  simp at h0
  simp [pointValue, readFp2, readWords, BitVec.add_assoc,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35]
  decide +kernel

theorem infinity_point_of_model (m : Arm64.Memory) (base : BitVec 64)
    (loaded : InfinityModelLoaded m base) :
    pointValue m base = coordinates (G1.zero : G2) :=
  infinity_point m base (infinity_words_of_bytes m base (infinity_bytes_of_model m base loaded))

#print axioms infinity_point_of_model
#print axioms infinity_point
end Crypto.BlsG2Mul.Standard.RISCV64
