import Proofs.Secp256k1Sign.Literal
import Proofs.Secp256k1Sign.SeedHeader
import Proofs.Secp256k1Sign.SeedScalars

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxHeartbeats 4500000
set_option maxRecDepth 26000

structure SourceTable (m : Memory) (pool : BitVec 64) : Prop where
  square : (readLimbs m (pool + 176#64)).value = R2
  x : (readLimbs m (pool + 208#64)).value = generator.x.raw.val
  y : (readLimbs m (pool + 240#64)).value = generator.y.raw.val
  z : (readLimbs m (pool + 40#64)).value = generator.z.raw.val

structure ConstantSlots (m : Memory) (sp : BitVec 64) : Prop where
  one : (readLimbs m (sp + 936#64)).value = 1
  square : (readLimbs m (sp + 968#64)).value = R2
  x : (readLimbs m (sp + 520#64)).value = generator.x.raw.val
  y : (readLimbs m (sp + 552#64)).value = generator.y.raw.val
  z : (readLimbs m (sp + 584#64)).value = generator.z.raw.val

def TableApart (sp pool : BitVec 64) : Prop :=
  ∀ i : Nat, i < 272 →
    1000 ≤ (pool + BitVec.ofNat 64 i - sp).toNat

structure ConstantLoads (m n : Memory) (sp pool : BitVec 64) : Prop where
  steps : ∃ a b c d : Memory,
    a = putOne m sp ∧
    Relocated a b (pool + 176#64) (sp + 968#64) ∧
    Relocated b c (pool + 208#64) (sp + 520#64) ∧
    Relocated c d (pool + 240#64) (sp + 552#64) ∧
    Relocated d n (pool + 40#64) (sp + 584#64)

variable {m n : Memory} {sp pool : BitVec 64}

theorem ConstantLoads.outside (h : ConstantLoads m n sp pool) (q : BitVec 64)
    (away : let i := (q - sp).toNat
      i < 520 ∨ (616 ≤ i ∧ i < 936) ∨ 1000 ≤ i) :
    n.cells q = m.cells q := by
  obtain ⟨_,b,c,d,rfl,sq,x,y,z⟩ := h.steps
  have a := put_one m sp
  dsimp only at away
  rw [z.outside _ (by bv_omega),y.outside _ (by bv_omega),x.outside _ (by bv_omega),
    sq.outside _ (by bv_omega),a.outside _ (by bv_omega)]

theorem ConstantLoads.perm (h : ConstantLoads m n sp pool) : n.perm = m.perm := by
  obtain ⟨_,b,c,d,rfl,sq,x,y,z⟩ := h.steps
  rw [z.perm,y.perm,x.perm,sq.perm,(put_one m sp).permissions]

theorem ConstantLoads.result (h : ConstantLoads m n sp pool) (apart : TableApart sp pool)
    (table : SourceTable m pool) : ConstantSlots n sp := by
  obtain ⟨_,b,c,d,rfl,sq,x,y,z⟩ := h.steps
  have one := put_one m sp
  have squareSrc : readLimbs (putOne m sp) (pool + 176#64) = readLimbs m (pool + 176#64) := by
    apply same_limbs
    intro i
    have sep := apart (176 + i.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at sep
    rw [one.outside _ (by bv_omega)]
  have xSrc : readLimbs b (pool + 208#64) = readLimbs m (pool + 208#64) := by
    apply same_limbs
    intro i
    have sep := apart (208 + i.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at sep
    rw [sq.outside _ (by bv_omega),one.outside _ (by bv_omega)]
  have ySrc : readLimbs c (pool + 240#64) = readLimbs m (pool + 240#64) := by
    apply same_limbs
    intro i
    have sep := apart (240 + i.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at sep
    rw [x.outside _ (by bv_omega),sq.outside _ (by bv_omega),one.outside _ (by bv_omega)]
  have zSrc : readLimbs d (pool + 40#64) = readLimbs m (pool + 40#64) := by
    apply same_limbs
    intro i
    have sep := apart (40 + i.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at sep
    rw [y.outside _ (by bv_omega),x.outside _ (by bv_omega),sq.outside _ (by bv_omega),one.outside _ (by bv_omega)]
  constructor
  · have same : readLimbs n (sp + 936#64) = readLimbs (putOne m sp) (sp + 936#64) := by
      apply same_limbs
      intro i
      have := i.isLt
      rw [z.outside _ (by bv_omega),y.outside _ (by bv_omega),x.outside _ (by bv_omega),sq.outside _ (by bv_omega)]
    rw [same,one.value]
  · have same : readLimbs n (sp + 968#64) = readLimbs b (sp + 968#64) := by
      apply same_limbs
      intro i
      have := i.isLt
      rw [z.outside _ (by bv_omega),y.outside _ (by bv_omega),x.outside _ (by bv_omega)]
    rw [same,sq.limbs,squareSrc,table.square]
  · have same : readLimbs n (sp + 520#64) = readLimbs c (sp + 520#64) := by
      apply same_limbs
      intro i
      have := i.isLt
      rw [z.outside _ (by bv_omega),y.outside _ (by bv_omega)]
    rw [same,x.limbs,xSrc,table.x]
  · have same : readLimbs n (sp + 552#64) = readLimbs d (sp + 552#64) := by
      apply same_limbs
      intro i
      have := i.isLt
      rw [z.outside _ (by bv_omega)]
    rw [same,y.limbs,ySrc,table.y]
  · rw [z.limbs,zSrc,table.z]

theorem ConstantSlots.keep (h : ConstantSlots m sp)
    (same : ∀ i : Nat, (520 ≤ i ∧ i < 616) ∨ (936 ≤ i ∧ i < 1000) →
      n.cells (sp + BitVec.ofNat 64 i) = m.cells (sp + BitVec.ofNat 64 i)) :
    ConstantSlots n sp := by
  have eq (off : Nat) (ok : (520 ≤ off ∧ off ≤ 584) ∨ (936 ≤ off ∧ off ≤ 968)) :
      readLimbs n (sp + BitVec.ofNat 64 off) = readLimbs m (sp + BitVec.ofNat 64 off) := by
    apply same_limbs
    intro i
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact same _ (by omega)
  constructor
  · rw [eq 936 (by decide),h.one]
  · rw [eq 968 (by decide),h.square]
  · rw [eq 520 (by decide),h.x]
  · rw [eq 552 (by decide),h.y]
  · rw [eq 584 (by decide),h.z]

theorem ConstantLoads.initial (h : ConstantLoads m n sp pool) (apart : TableApart sp pool)
    (table : SourceTable m pool) (fixed : Bool) {tail : ByteArray} (size : tail.size = 64)
    (seed : BytesAt m (sp + 121#64) tail) :
    ConstantSlots (seedHeader n sp fixed) sp ∧
      MacState (seedHeader n sp fixed) sp k0 v0 tail := by
  constructor
  · apply (h.result apart table).keep
    intro i hi
    exact seed_header_outside _ _ _ _ (by bv_omega)
  · apply seed_header_state fixed size
    apply seed.transport
    intro i
    have := i.isLt
    apply h.outside
    dsimp only
    left
    bv_omega

end Crypto.Secp256k1.Sign
