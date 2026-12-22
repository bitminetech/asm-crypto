import Proofs.Secp256k1Sign.ConstantSlots
import Proofs.Secp256k1Sign.MacAccess

namespace Crypto.Secp256k1.Sign
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

/-- The caller stack below the signer's SP and the first 1000 bytes above it.
    The saved nonvolatile registers lie above the active buffers. -/
def work (sp : BitVec 64) (depth : Nat) : Region :=
  ⟨sp - BitVec.ofNat 64 depth,depth + 1000⟩

def slotAt (sp : BitVec 64) (off width : Nat) : Region :=
  ⟨sp + BitVec.ofNat 64 off,width⟩

def substack (sp : BitVec 64) (link bytes : Nat) : Region :=
  stackRegion (sp - BitVec.ofNat 64 link) bytes

structure Space (sp : BitVec 64) (depth : Nat) : Prop where
  lower : depth ≤ sp.toNat
  upper : sp.toNat + 1000 ≤ 2^64
  aligned : sp.toNat % 16 = 0

def Within (r outer : Region) := ∀ p, r.Contains p → outer.Contains p

theorem Within.away {r s t : Region} (h : Within r s) (d : s.Disjoint t) : r.Disjoint t :=
  fun p g => d p ⟨h p g.1,g.2⟩

variable {sp : BitVec 64} {depth : Nat}

theorem Space.work_eq (h : Space sp depth) (p : BitVec 64) :
    (work sp depth).Contains p ↔ sp.toNat - depth ≤ p.toNat ∧ p.toNat < sp.toNat + 1000 := by
  have := h.lower
  simp only [work,Region.Contains]
  bv_omega

theorem Space.mac (h : Space sp depth) (ok : 896 ≤ depth) (p : BitVec 64)
    (cell : MacCell sp p) : (work sp depth).Contains p := by
  unfold MacCell at cell
  rw [h.work_eq]
  omega

theorem Space.slot (h : Space sp depth) (off size : Nat) (fits : off+size ≤ 1000) :
    (slotAt sp off size).Valid ∧ Within (slotAt sp off size) (work sp depth) := by
  have := h.upper
  constructor
  · simp only [slotAt,Region.Valid]
    bv_omega
  · intro p hp
    rw [h.work_eq]
    simp only [slotAt,Region.Contains] at hp
    bv_omega

theorem Space.slot_align (h : Space sp depth) (off size : Nat) (aligned : off % 8 = 0) :
    (slotAt sp off size).base.toNat % 8 = 0 := by
  have := h.aligned
  simp only [slotAt]
  bv_omega

theorem Space.slots (h : Space sp depth) (a b n m : Nat)
    (one : a+n ≤ 1000) (two : b+m ≤ 1000) (sep : a+n ≤ b ∨ b+m ≤ a) :
    (slotAt sp a n).Disjoint (slotAt sp b m) := by
  have := h.upper
  intro p
  simp only [slotAt,Region.Contains]
  bv_omega

theorem Space.stack (h : Space sp depth) (link bytes : Nat) (fits : link + bytes ≤ depth) :
    (substack sp link bytes).Valid ∧ Within (substack sp link bytes) (work sp depth) := by
  have := h.lower
  constructor
  · simp only [substack,stackRegion,Region.Valid]
    bv_omega
  · intro p hp
    rw [h.work_eq]
    simp only [substack,stackRegion,Region.Contains] at hp
    bv_omega

theorem Space.stack_slot (h : Space sp depth) (link bytes off size : Nat)
    (fits : link + bytes ≤ depth) (bound : off+size ≤ 1000) :
    (substack sp link bytes).Disjoint (slotAt sp off size) := by
  have lo := h.lower
  have hi := h.upper
  intro p
  simp only [substack,stackRegion,slotAt,Region.Contains]
  bv_omega

theorem Space.return_slot (h : Space sp depth) (bytes : Nat) (fits : 8 + bytes ≤ depth) :
    (substack sp 8 bytes).Disjoint (substack sp 0 8) := by
  have := h.lower
  intro p
  simp only [substack,stackRegion,Region.Contains]
  bv_omega

theorem Space.slot_not_outside (h : Space sp depth) (off bytes : Nat) (fit : off+bytes ≤ 1000)
    (p : BitVec 64) (inside : (slotAt sp off bytes).Contains p) : (p - sp).toNat < 1000 := by
  have := h.upper
  simp only [slotAt,Region.Contains] at inside
  bv_omega

theorem Space.table (h : Space sp depth) {pool : BitVec 64} {size : Nat} (bound : 272 ≤ size)
    (valid : (⟨pool,size⟩ : Region).Valid) (sep : (work sp depth).Disjoint ⟨pool,size⟩) :
    TableApart sp pool := by
  intro i hi
  have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ valid i (show i < size by omega)
  have avoid : ¬(work sp depth).Contains (pool + BitVec.ofNat 64 i) := fun x => sep _ ⟨x,hit⟩
  rw [h.work_eq] at avoid
  have := h.upper
  bv_omega

end Crypto.Secp256k1.Sign
