import Proofs.Secp256k1Sign.ConstantSlots

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open EthLib.Cryptography.Word64 (rawOfNat_val)

set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

structure Coordinates (m : Memory) (p : BitVec 64) (q : PointMul.Point) : Prop where
  x : (readLimbs m p).value = q.x.raw.val
  y : (readLimbs m (p + 32#64)).value = q.y.raw.val
  z : (readLimbs m (p + 64#64)).value = q.z.raw.val

def LocalWords (m n : Memory) (sp : BitVec 64) : Prop :=
  ∀ p, (p - sp).toNat < 1000 → n.cells p = m.cells p

variable {m n : Memory} {sp p : BitVec 64} {q : PointMul.Point}

theorem LocalWords.word (h : LocalWords m n sp) (off : Nat) (bound : off + 32 ≤ 1000) :
    readLimbs n (sp + BitVec.ofNat 64 off) = readLimbs m (sp + BitVec.ofNat 64 off) := by
  apply same_limbs
  intro i
  have := i.isLt
  apply h
  bv_omega

theorem LocalWords.generator (h : LocalWords m n sp) (c : ConstantSlots m sp) :
    Coordinates n (sp + 520#64) PublicKey.generator := by
  constructor
  · rw [h.word 520 (by decide),c.x]
  · rw [BitVec.add_assoc]
    exact (congrArg Crypto.P256.ModAdd.Words.value (h.word 552 (by decide))).trans c.y
  · rw [BitVec.add_assoc]
    exact (congrArg Crypto.P256.ModAdd.Words.value (h.word 584 (by decide))).trans c.z

theorem LocalWords.product (h : LocalWords m n sp) (c : Coordinates m (sp + 616#64) q) :
    Coordinates n (sp + 616#64) q := by
  constructor
  · rw [h.word 616 (by decide),c.x]
  · rw [BitVec.add_assoc]
    exact (congrArg Crypto.P256.ModAdd.Words.value (h.word 648 (by decide))).trans
      (by have e := c.y; rw [BitVec.add_assoc] at e; exact e)
  · rw [BitVec.add_assoc]
    exact (congrArg Crypto.P256.ModAdd.Words.value (h.word 680 (by decide))).trans
      (by have e := c.z; rw [BitVec.add_assoc] at e; exact e)

theorem Coordinates.canonical (c : Coordinates m p q) (i : Fin 3) :
    (readLimbs m (p + BitVec.ofNat 64 (32 * i.val))).value < PointAffine.prime := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · change (readLimbs m (p + 0#64)).value < _
    rw [BitVec.add_zero,c.x]
    exact q.x.lt
  · exact lt_of_eq_of_lt c.y q.y.lt
  · exact lt_of_eq_of_lt c.z q.z.lt

theorem affine_decoded {a b d : Nat} (ha : a < PointAffine.prime) (hb : b < PointAffine.prime)
    (hd : d < PointAffine.prime) (x : a = q.x.raw.val) (y : b = q.y.raw.val) (z : d = q.z.raw.val) :
    PointAffine.reference ⟨PointAffine.ofResidue a ha,PointAffine.ofResidue b hb,PointAffine.ofResidue d hd⟩ =
      PointAffine.reference ⟨q.x,q.y,q.z⟩ := by
  have decode (v : Nat) (bound : v < PointAffine.prime) (w : PointAdd.Montgomery) (eq : v = w.raw.val) :
      PointAdd.field (PointAffine.ofResidue v bound) = PointAdd.field w := by
    apply Fin.ext
    change (EthLib.Cryptography.Word64.rawOfNat v).val = w.raw.val
    rw [rawOfNat_val v (bound.trans (by decide +kernel)),eq]
  change ((PointAdd.field (PointAffine.ofResidue a ha) *
      EthLib.Cryptography.Fin.inverse (PointAdd.field (PointAffine.ofResidue d hd))).val,
    (PointAdd.field (PointAffine.ofResidue b hb) *
      EthLib.Cryptography.Fin.inverse (PointAdd.field (PointAffine.ofResidue d hd))).val) = _
  rw [decode _ ha _ x,decode _ hb _ y,decode _ hd _ z]
  rfl

end Crypto.Secp256k1.Sign
