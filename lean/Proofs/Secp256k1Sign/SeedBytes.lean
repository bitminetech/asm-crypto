import Proofs.Secp256k1Sign.MacSeed
import Proofs.Secp256k1Sign.Serialize

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside read64_byte)
open Crypto.Kzg.FrFromDigest (digestAt)
open EthLib.Base.ByteOrder (ofBE)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

def Separate32 (p q : BitVec 64) : Prop :=
  ∀ i : Fin 32, 32 ≤ (p + BitVec.ofNat 64 i.val - q).toNat

def stream32 (m : Memory) (p q : BitVec 64) : Nat → Memory
  | 0 => m
  | i+1 =>
    let u := stream32 m p q i
    u.write64 (q + BitVec.ofNat 64 (8 * i)) (u.read64 (p + BitVec.ofNat 64 (8 * i)))

theorem stream32_eq (m : Memory) (p q : BitVec 64) (apart : Separate32 p q)
    (n : Nat) (hn : n ≤ 4) : stream32 m p q n = writeWords m q (tagWords m p) n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have same : (writeWords m q (tagWords m p) i).read64 (p + BitVec.ofNat 64 (8 * i)) =
        m.read64 (p + BitVec.ofNat 64 (8 * i)) := by
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro j
      apply writeWords_outside
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact Nat.le_trans (by omega : 8*i ≤ 32) (apart ⟨8*i+j.val,by omega⟩)
    rw [stream32,ih (by omega),writeWords,same]
    rfl

structure Relocated (m n : Memory) (p q : BitVec 64) : Prop where
  byte : ∀ i : Fin 32, n.read8 (q + BitVec.ofNat 64 i.val) = m.read8 (p + BitVec.ofNat 64 i.val)
  outside : ∀ a : BitVec 64, 32 ≤ (a - q).toNat → n.cells a = m.cells a
  perm : n.perm = m.perm

theorem relocate_words (m : Memory) (p q : BitVec 64) :
    Relocated m (writeWords m q (tagWords m p) 4) p q := by
  refine ⟨?_,writeWords_outside m q (tagWords m p) 4,by funext a;simp⟩
  intro n
  let i := n.val
  have hi : i < 32 := n.isLt
  let k : Fin 8 := ⟨i%8,by omega⟩
  have octet := writeWords_byte m q (tagWords m p) 4 (i/8) k (by omega) (by decide)
  have atByte : 8 * (i/8) + k.val = i := by dsimp [k];omega
  rw [tagWords,read64_byte] at octet
  simp only [BitVec.add_assoc,← BitVec.ofNat_add,atByte] at octet
  exact octet

theorem seed_bytes {m t n : Memory} {p sp : BitVec 64} {w : Crypto.P256.ModAdd.Words}
    (hash : Vector UInt8 32) (word : w.value = ofBE hash.toList % order)
    (emit : Emitted m t (sp + 153#64) w) (copy : Relocated t n p (sp + 121#64))
    (apart : Separate32 p (sp + 153#64)) :
    BytesAt n (sp + 121#64) (seedMaterial (digestAt m p) hash) := by
  apply BytesAt.append
  · intro i
    have hi : i.val < 32 := by simpa [ByteArray.size] using i.isLt
    rw [copy.byte ⟨i.val,hi⟩, getElem!_pos _ i.val i.isLt]
    have same : t.read8 (p + BitVec.ofNat 64 i.val) = m.read8 (p + BitVec.ofNat 64 i.val) := by
      unfold Memory.read8
      rw [emit.outside _ (apart ⟨i.val,hi⟩)]
    rw [same]
    simp [digestAt,octets]
  · rw [show (ByteArray.mk (digestAt m p).toArray).size = 32 by simp [ByteArray.size],
      BitVec.add_assoc,← word]
    apply BytesAt.transport (m := t)
    · intro i
      have hi : i.val < 32 := by simpa [EthLib.Cryptography.Rfc6979.int2octets,ByteArray.size] using i.isLt
      rw [getElem!_pos _ i.val i.isLt]
      exact emit.byte ⟨i.val,hi⟩
    · intro i
      have hi : i.val < 32 := by simpa [EthLib.Cryptography.Rfc6979.int2octets,ByteArray.size] using i.isLt
      apply copy.outside
      bv_omega

end Crypto.Secp256k1.Sign
