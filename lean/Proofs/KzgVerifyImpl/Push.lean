import Proofs.KzgVerifyImpl.Initial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.HMACSHA256 (regionSlice_valid)

variable {l : Layout} {k : Stack} {m n : Arm64.Memory} {arg : Input}

theorem return_valid (room : k.fits) : k.returnSlot.Valid := by
  rw [← k.slice_link]
  exact regionSlice_valid _ _ _ (Stack.valid room) (by change _ ≤ k.size; unfold Stack.size;omega)

theorem link_data (v : Space l k) (ac : Retained m n)
    (f : ∀ p, ¬k.returnSlot.Contains p → n.cells p = m.cells p)
    (i : Phase) (d : Data l m arg i) : Trail l k m n ∧ Data l n arg i := by
  have keep (b : Slot) : Update l k b m n := Update.link v ac f
  have inputs := (keep .count).operands v (by trivial) d.operands
  have delta := (keep .count).g1 v.layout .p (by decide) (by decide)
    (g := first arg)
  have negative := (keep .count).g2 v.layout .h (by decide) (by decide)
    (q := EthLib.Cryptography.Bls.G1.neg EthLib.Cryptography.Bls.G2.generator)
  have copied := (keep .count).g1 v.layout .copy (by decide) (by decide) (g := arg.proof)
  have z := (keep .count).preserved v.layout .work (by decide) 32 (by decide)
  have header : n.read64 l.pairs = m.read64 l.pairs :=
    BlsPairingCheck.keep_word ((keep .work).unchanged (b := .count) (by decide)) (v.layout.extent .count)
  refine ⟨(keep .count).toTrail,?_⟩
  cases i <;> simp only [Data] at d ⊢
  · exact ⟨inputs⟩
  · exact ⟨inputs,
      d.residue.keep z.1 z.2⟩
  · exact ⟨inputs,
      ((keep .count).number v.layout (by decide)).trans d.scalar⟩
  · exact ⟨inputs,
      ((keep .count).number v.layout (by decide)).trans d.scalar,
      (keep .count).g1 v.layout .p (by decide) (by decide) d.generator⟩
  · exact ⟨inputs,
      (keep .count).g1 v.layout .work (by decide) (by decide) d.product⟩
  · exact ⟨inputs,
      delta d.delta⟩
  · exact ⟨inputs,
      delta d.delta,
      (keep .count).g2 v.layout .h (by decide) (by decide) d.twist⟩
  · exact ⟨inputs,
      delta d.delta,
      negative d.negative⟩
  · exact ⟨inputs,
      delta d.delta,
      negative d.negative,
      copied d.copied⟩
  · exact ⟨inputs,
      delta d.delta,
      negative d.negative,
      copied d.copied,
      d.residue.keep z.1 z.2⟩
  · exact ⟨inputs,
      delta d.delta,
      negative d.negative,
      copied d.copied,
      ((keep .count).number v.layout (by decide)).trans d.scalar⟩
  · exact ⟨inputs,
      delta d.delta,
      negative d.negative,
      copied d.copied,
      ((keep .count).number v.layout (by decide)).trans d.scalar,
      (keep .count).g2 v.layout .q (by decide) (by decide) d.generator⟩
  · exact ⟨inputs,
      delta d.delta,
      negative d.negative,
      copied d.copied,
      (keep .count).g2 v.layout .work (by decide) (by decide) d.product⟩
  · exact ⟨inputs,
      delta d.delta,
      negative d.negative,
      copied d.copied,
      (keep .count).g2 v.layout .q (by decide) (by decide) d.difference⟩
  · exact ⟨inputs,
      delta d.delta,
      negative d.negative,
      copied d.copied,
      (keep .count).g2 v.layout .q (by decide) (by decide) d.difference,
      header.trans d.count⟩

#print axioms return_valid
#print axioms link_data

end Crypto.Kzg.VerifyImpl
