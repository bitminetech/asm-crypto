import Proofs.Secp256k1Sign.WorkspaceGrants

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

/-- A child can use its own stack and one contiguous output in the parent frame. -/
structure BufferUpdate (m n : Memory) (sp : BitVec 64) (depth off len : Nat) : Prop where
  space : Space sp depth
  fits : off + len ≤ 1000
  keep : ∀ p : BitVec 64, (p.toNat < sp.toNat - depth ∨ sp.toNat ≤ p.toNat) →
    (p.toNat < sp.toNat + off ∨ sp.toNat + off + len ≤ p.toNat) → n.cells p = m.cells p

variable {m n : Memory} {sp : BitVec 64} {depth off len : Nat}

theorem BufferUpdate.child (w : Space sp depth) (fit : off + len ≤ 1000)
    {link bytes : Nat} (cap : link + bytes ≤ depth)
    (kept : ∀ p, ¬ (substack sp link bytes).Contains p → ¬ (slotAt sp off len).Contains p →
      ¬ (substack sp 0 link).Contains p → n.cells p = m.cells p) :
    BufferUpdate m n sp depth off len := by
  refine ⟨w,fit,?_⟩
  intro p bot top
  have lo := w.lower
  have hi := w.upper
  apply kept
  all_goals simp only [substack,Crypto.HMACSHA256.stackRegion,slotAt,Region.Contains]
  all_goals bv_omega

theorem BufferUpdate.outside (h : BufferUpdate m n sp depth off len)
    (p : BitVec 64) (away : ¬ (work sp depth).Contains p) : n.cells p = m.cells p := by
  rw [h.space.work_eq] at away
  have := h.fits
  exact h.keep p (by omega) (by omega)

theorem BufferUpdate.local_byte (h : BufferUpdate m n sp depth off len)
    (i : Nat) (hi : i < 1000) (away : i < off ∨ off + len ≤ i) :
    n.cells (sp + BitVec.ofNat 64 i) = m.cells (sp + BitVec.ofNat 64 i) := by
  have := h.space.upper
  exact h.keep _ (by bv_omega) (by bv_omega)

theorem BufferUpdate.word (h : BufferUpdate m n sp depth off len) (i : Nat)
    (hi : i + 32 ≤ 1000) (away : i + 32 ≤ off ∨ off + len ≤ i) :
    readLimbs n (sp + BitVec.ofNat 64 i) = readLimbs m (sp + BitVec.ofNat 64 i) := by
  apply same_limbs
  intro j
  have := j.isLt
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.local_byte _ (by omega) (by omega)

theorem BufferUpdate.signing (h : BufferUpdate m n sp depth off len)
    (bounds : 616 ≤ off ∧ off + len ≤ 936) {d e : Nat} (frame : SigningFrame m sp d e) :
    SigningFrame n sp d e := by
  apply frame.keep
  intro i region
  exact h.local_byte i (by omega) (by omega)

theorem BufferUpdate.slots (h : BufferUpdate m n sp depth off len)
    (lo : 192 ≤ off) {a : Slots} (slots : SlotsAt m sp a) : SlotsAt n sp a := by
  refine ⟨slots.bounded,?_,?_⟩
  · rw [h.word 128 (by decide) (by omega),slots.x]
  · rw [h.word 160 (by decide) (by omega),slots.s]

theorem BufferUpdate.mac (h : BufferUpdate m n sp depth off len)
    (lo : 192 ≤ off) {k v tail : ByteArray} (state : MacState m sp k v tail) :
    MacState n sp k v tail := by
  apply state.keep
  intro i hi
  have := state.tailSize
  exact h.local_byte i (by omega) (by omega)

end Crypto.Secp256k1.Sign
