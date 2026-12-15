import Proofs.BlsEthAggregatePubkeys.X86ToCompress

namespace Crypto.BlsG1Compress.X86_64

local instance PublicShiftBaselineProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨false⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)


open Crypto.BlsEthAggregatePubkeys.X86_64 (AtCompress layoutAt)
open Crypto.BlsG1Mul.Standard.X86_64 (loaded_from_cells)

theorem SkData.shift_public {base entry : Val} {u s : Cpu} {a : Authority}
    (d : SkData base u a) (h : AtCompress entry u s)
    (away : ∀ p, imageMember base (skIndex base u) p ∨ constantsMember base (skIndex base u) p →
      ¬(layoutAt u).area.Contains p) : SkData base s a := by
  have keep (p) (hit : constantsMember base (skIndex base u) p) := h.frame p (away p (.inr hit))
  have old := sk_affine (s := skIndex base u) rfl rfl (d.childCanonical .affine)
  have eq := (sk_affine (s := skIndex base s) rfl rfl (d.childCanonical .affine)).trans old.symm
  refine ⟨?_,?_,?_,d.childCanonical,?_,sk_stable d.affineConstants keep old,d.signValid,d.signAligned,?_⟩
  · intro i
    rw [imageRegion,sk_address eq i];exact d.validCode i
  · intro i
    rw [sk_address eq i]
    apply loaded_from_cells (d.loaded i) (d.validCode i)
    intro p hit
    simp only [byteView,Arm64.Memory.ofFn,h.frame p (away p (.inl ⟨i,hit⟩))]
  · intro i
    rw [sk_address eq i];exact d.codeRights i
  · intro p hit
    rw [sk_constants eq p] at hit
    exact d.readConstants p hit
  · let addr := Callee.signBit.base base

    change readLimbs s.mem (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion addr).base = _
    rw [← d.signModulus]
    have extent := d.signValid
    change (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion addr).base.toNat + 56 ≤ 2^64 at extent
    apply limbs_agree _ (show (⟨(Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion addr).base, 48⟩ : Region).Valid by
      change (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion addr).base.toNat + 48 ≤ 2^64
      omega)
    intro p h
    have hit : (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion addr).Contains p :=
      ⟨h.1, by have hi := h.2; change p.toNat < (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion addr).base.toNat + 48 at hi; change p.toNat < (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion addr).base.toNat + 56; omega⟩
    exact keep p (.inr (.inr hit))

end Crypto.BlsG1Compress.X86_64
