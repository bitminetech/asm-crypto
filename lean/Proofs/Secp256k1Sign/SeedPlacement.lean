import Proofs.Secp256k1Sign.ConstantSlots

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)
open Crypto.ARM64.Imported (write64_cells_outside)
open EthLib.Base.ByteOrder (ofBE)

set_option maxRecDepth 22000
set_option maxHeartbeats 4200000

def ClearOfLocals (p sp : BitVec 64) : Prop :=
  ∀ i : Fin 32, 1000 ≤ (p + BitVec.ofNat 64 i.val - sp).toNat

def padWord (m : Memory) (sp : BitVec 64) (fixed : Bool) :=
  if fixed then m.write64 (sp + 184#64) 0 else m

structure SeedPlacement (m n : Memory) (sp p : BitVec 64) (d : Nat) (hash : Vector UInt8 32) : Prop where
  scalar : (readLimbs n (sp + 424#64)).value = d
  digest : (readLimbs n (sp + 456#64)).value = ofBE hash.toList % order
  seed : BytesAt n (sp + 121#64) (seedMaterial (digestAt m p) hash)
  outside : ∀ q, 1000 ≤ (q-sp).toNat → n.cells q = m.cells q
  perm : n.perm = m.perm

variable {m n a b c : Memory} {sp p pool : BitVec 64} {d : Nat} {hash : Vector UInt8 32}

theorem place_seed {fixed : Bool} {w : Words}
    (apart : ClearOfLocals p sp)
    (slots : SeedScalars m a sp d (ofBE hash.toList % order))
    (pad : b = padWord a sp fixed)
    (word : w.value = ofBE hash.toList % order)
    (emit : Emitted b c (sp + 153#64) w)
    (copy : Relocated c n p (sp + 121#64)) :
    SeedPlacement m n sp p d hash := by
  have before (q : BitVec 64) (away : 192 ≤ (q-sp).toNat) : b.cells q = a.cells q := by
    rw [pad,padWord]
    split
    · exact write64_cells_outside _ _ _ _ (by bv_omega)
    · rfl
  have after (q : BitVec 64) (away : 192 ≤ (q-sp).toNat) : n.cells q = a.cells q := by
    rw [copy.outside _ (by bv_omega),emit.outside _ (by bv_omega),before q away]
  have same : digestAt b p = digestAt m p := by
    apply digest_kept
    intro i
    have := apart i
    rw [before _ (by omega),slots.outside _ (by bv_omega)]
  constructor
  · rw [← slots.secret]
    apply congrArg Words.value
    apply same_limbs
    intro i
    have := i.isLt
    exact after _ (by bv_omega)
  · rw [← slots.digest]
    apply congrArg Words.value
    apply same_limbs
    intro i
    have := i.isLt
    exact after _ (by bv_omega)
  · rw [← same]
    apply seed_bytes hash word emit copy
    intro i
    have := apart i
    bv_omega
  · intro q h
    rw [after _ (by omega),slots.outside _ (by bv_omega)]
  · rw [copy.perm,funext emit.perm,pad,← slots.permissions]
    funext q
    cases fixed <;> simp [padWord,Memory.write64]

theorem SeedPlacement.table (h : SeedPlacement m n sp p d hash)
    (apart : TableApart sp pool) (tab : SourceTable m pool) : SourceTable n pool := by
  have same (off : Nat) (le : off ≤ 240) : readLimbs n (pool + BitVec.ofNat 64 off) =
      readLimbs m (pool + BitVec.ofNat 64 off) := by
    apply same_limbs
    intro i
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.outside _ (apart _ (by omega))
  exact ⟨by rw [same 176 (by decide),tab.square],by rw [same 208 (by decide),tab.x],
    by rw [same 240 (by decide),tab.y],by rw [same 40 (by decide),tab.z]⟩

structure SigningFrame (m : Memory) (sp : BitVec 64) (d e : Nat) : Prop where
  constants : ConstantSlots m sp
  secret : (readLimbs m (sp + 424#64)).value = d
  digest : (readLimbs m (sp + 456#64)).value = e

theorem SigningFrame.keep {e : Nat} (h : SigningFrame m sp d e)
    (same : ∀ i : Nat, (424 ≤ i ∧ i < 488) ∨ (520 ≤ i ∧ i < 616) ∨ (936 ≤ i ∧ i < 1000) →
      n.cells (sp + BitVec.ofNat 64 i) = m.cells (sp + BitVec.ofNat 64 i)) :
    SigningFrame n sp d e := by
  refine ⟨h.constants.keep (fun i hi => same i (.inr hi)),?_,?_⟩
  · rw [← h.secret]
    apply congrArg Words.value
    apply same_limbs
    intro i
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact same _ (by left;omega)
  · rw [← h.digest]
    apply congrArg Words.value
    apply same_limbs
    intro i
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact same _ (by left;omega)

theorem SeedPlacement.ready (h : SeedPlacement m n sp p d hash) (apart : TableApart sp pool)
    (table : SourceTable m pool) (loads : ConstantLoads n a sp pool)
    (fixed : Bool) (init : b = seedHeader a sp fixed) :
    SigningFrame b sp d (ofBE hash.toList % order) ∧
    MacState b sp k0 v0 (seedMaterial (digestAt m p) hash) ∧
    (fixed = true → b.read8 (sp + 120#64) = 0#8) ∧
    b.perm = m.perm ∧ ∀ q, 1000 ≤ (q-sp).toNat → b.cells q = m.cells q := by
  subst b
  obtain ⟨c,mac⟩ := loads.initial apart (h.table apart table) fixed (seed_size _ _) h.seed
  have same (off : Nat) (lo : 424 ≤ off) (hi : off ≤ 456) :
      readLimbs (seedHeader a sp fixed) (sp + BitVec.ofNat 64 off) =
        readLimbs n (sp + BitVec.ofNat 64 off) := by
    apply same_limbs
    intro i
    have := i.isLt
    rw [seed_header_outside _ _ _ _ (by bv_omega)]
    apply loads.outside
    dsimp only
    left
    bv_omega
  refine ⟨⟨c,?_,?_⟩,mac,?_,?_,?_⟩
  · rw [same 424 (by decide) (by decide),h.scalar]
  · rw [same 456 (by decide) (by decide),h.digest]
  · rintro rfl
    exact seed_header_zero _ _
  · rw [seed_header_perm,loads.perm,h.perm]
  · intro q hq
    rw [seed_header_outside _ _ _ q (by omega),loads.outside q (by dsimp only;omega),h.outside q hq]

end Crypto.Secp256k1.Sign
