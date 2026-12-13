import Proofs.Ed25519Verify.ARM64Products
import Proofs.Ed25519Verify.ARM64NegateProgress

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PointEncode (coordinate)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)

structure NegatedProducts (s t : State) : Prop where
  baseBytes : pointAt t (t.sp + 128#64) = pointAt s (s.sp + 128#64)
  x : coordinate (pointAt t (t.sp + 256#64)) 0 =
    Crypto.Ed25519.Sub.reference zeroEncoding (coordinate (pointAt s (s.sp + 256#64)) 0)
  y : coordinate (pointAt t (t.sp + 256#64)) 1 = coordinate (pointAt s (s.sp + 256#64)) 1
  z : coordinate (pointAt t (t.sp + 256#64)) 2 = coordinate (pointAt s (s.sp + 256#64)) 2
  tCoord : coordinate (pointAt t (t.sp + 256#64)) 3 =
    Crypto.Ed25519.Sub.reference zeroEncoding (coordinate (pointAt s (s.sp + 256#64)) 3)

private theorem slotCoordinate (s : State) (offset : Nat) (i : Fin 4) :
    coordinate (pointAt s (s.sp + BitVec.ofNat 64 offset)) i =
      fieldAt s (s.sp + BitVec.ofNat 64 (offset + i.val * 32)) := by
  rw [pointAt_coordinate, BitVec.ofNat_add, BitVec.add_assoc]

attribute [local irreducible] fieldAt Crypto.Ed25519.Sub.reference in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem StagePair.negatedProducts {base text scopeL scopeR rootL rootR s t limit}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t 208 limit)
    (imgL : NegateImage base text rootL) (imgR : NegateImage base text rootR) :
    ∃ u v, Nonempty (StagePair ctx u v 284 (limit + 61)) ∧ NegatedProducts s u ∧ NegatedProducts t v := by
  obtain ⟨a, b, ⟨z⟩, zL, zR, kzL, kzR⟩ := p.prepareZero
  obtain ⟨x, y, ⟨xd⟩, xL, xR, kxL, kxR⟩ := z.negate (field := .x) imgL imgR
  obtain ⟨u, v, ⟨td⟩, tL, tR, ktL, ktR⟩ := xd.negate (field := .t) imgL imgR
  have value {s a x u : State}
      (zero : fieldAt a (a.sp + 576#64) = zeroEncoding)
      (keepZ : ∀ n, n + 32 ≤ 576 → fieldAt a (a.sp + BitVec.ofNat 64 n) = fieldAt s (s.sp + BitVec.ofNat 64 n))
      (newX : fieldAt x (x.sp + 256#64) =
        Crypto.Ed25519.Sub.reference (fieldAt a (a.sp + 576#64)) (fieldAt a (a.sp + 256#64)))
      (keepX : ∀ n, 32 ≤ n → 1216 + n + 32 ≤ 1920 → (n + 32 ≤ 256 ∨ 256 + 32 ≤ n) →
        fieldAt x (x.sp + BitVec.ofNat 64 n) = fieldAt a (a.sp + BitVec.ofNat 64 n))
      (newT : fieldAt u (u.sp + 352#64) =
        Crypto.Ed25519.Sub.reference (fieldAt x (x.sp + 576#64)) (fieldAt x (x.sp + 352#64)))
      (keepT : ∀ n, 32 ≤ n → 1216 + n + 32 ≤ 1920 → (n + 32 ≤ 352 ∨ 352 + 32 ≤ n) →
        fieldAt u (u.sp + BitVec.ofNat 64 n) = fieldAt x (x.sp + BitVec.ofNat 64 n)) : NegatedProducts s u := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply pointSlotStable
      intro i
      have bound : 128 + i.val * 32 + 32 ≤ 256 := by omega
      exact (keepT _ (by omega) (by omega) (.inl (by omega))).trans
        ((keepX _ (by omega) (by omega) (.inl bound)).trans (keepZ _ (by omega)))
    · rw [slotCoordinate u 256 0, slotCoordinate s 256 0]
      rw [show 256 + (0 : Fin 4).val * 32 = 256 from rfl]
      exact (keepT 256 (by decide) (by decide) (.inl (by decide))).trans
        (newX.trans (congrArg₂ Crypto.Ed25519.Sub.reference zero (keepZ 256 (by decide))))
    · rw [slotCoordinate u 256 1, slotCoordinate s 256 1]
      rw [show 256 + (1 : Fin 4).val * 32 = 288 from rfl]
      exact (keepT 288 (by decide) (by decide) (.inl (by decide))).trans
        ((keepX 288 (by decide) (by decide) (.inr (by decide))).trans (keepZ 288 (by decide)))
    · rw [slotCoordinate u 256 2, slotCoordinate s 256 2]
      rw [show 256 + (2 : Fin 4).val * 32 = 320 from rfl]
      exact (keepT 320 (by decide) (by decide) (.inl (by decide))).trans
        ((keepX 320 (by decide) (by decide) (.inr (by decide))).trans (keepZ 320 (by decide)))
    · rw [slotCoordinate u 256 3, slotCoordinate s 256 3]
      rw [show 256 + (3 : Fin 4).val * 32 = 352 from rfl]
      exact newT.trans (congrArg₂ Crypto.Ed25519.Sub.reference
        ((keepX 576 (by decide) (by decide) (.inr (by decide))).trans zero)
        ((keepX 352 (by decide) (by decide) (.inr (by decide))).trans (keepZ 352 (by decide))))
  have count : td.events.length ≤ limit + 61 := by have h := td.bound; omega
  exact ⟨u, v, ⟨⟨td.events, td.left, td.right, td.cursorL, td.cursorR, count⟩⟩,
    value zL kzL xL kxL tL ktL, value zR kzR xR kxR tR ktR⟩

end Crypto.Ed25519.Verify.ARM64
