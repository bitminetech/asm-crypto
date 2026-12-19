import Proofs.Secp256k1Verify.WorkspaceGrants

namespace Crypto.Secp256k1.Verify
open Sign (order R2 product_lt)
open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

/-- A child can use its own stack and one contiguous output in the parent frame. -/
structure BufferUpdate (m n : Memory) (sp : BitVec 64) (depth off len : Nat) : Prop where
  space : Space sp depth
  fits : off + len ≤ 832
  keep : ∀ p : BitVec 64, (p.toNat < sp.toNat - depth ∨ sp.toNat ≤ p.toNat) →
    (p.toNat < sp.toNat + off ∨ sp.toNat + off + len ≤ p.toNat) → n.cells p = m.cells p

variable {m n : Memory} {sp : BitVec 64} {depth off len : Nat}

theorem BufferUpdate.child (w : Space sp depth) (fit : off + len ≤ 832)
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
    (i : Nat) (hi : i < 832) (away : i < off ∨ off + len ≤ i) :
    n.cells (sp + BitVec.ofNat 64 i) = m.cells (sp + BitVec.ofNat 64 i) := by
  have := h.space.upper
  exact h.keep _ (by bv_omega) (by bv_omega)

theorem BufferUpdate.word (h : BufferUpdate m n sp depth off len) (i : Nat)
    (hi : i + 32 ≤ 832) (away : i + 32 ≤ off ∨ off + len ≤ i) :
    readLimbs n (sp + BitVec.ofNat 64 i) = readLimbs m (sp + BitVec.ofNat 64 i) := by
  apply Sign.same_limbs
  intro j
  have := j.isLt
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.local_byte _ (by omega) (by omega)

end Crypto.Secp256k1.Verify
