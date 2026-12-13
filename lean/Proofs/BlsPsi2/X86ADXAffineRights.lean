import Proofs.BlsPsi2.X86ADXAffineGeometry

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXAffineRights : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Keccak256 (byteLength)

def childAuthority (parent : Authority) (scope : BorrowScope) : Authority where
  readable p := parent.readable p ∧ scope.protected p
  writable p := parent.writable p ∧ scope.exclusive p
  executable p := parent.executable p ∧ scope.protected p

theorem child_scoped (parent : Authority) (scope : BorrowScope) :
    Crypto.HMACSHA256.X86_64.ScopedAuthority scope (childAuthority parent scope) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

theorem affine_spill_inside {base : Val} (c : Invocation base) (p : Val) :
    (affineFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 0+1512 ≤ 1768; decide) p

theorem callSlot_inside {base : Val} (c : Invocation base) (p : Val) :
    (callSlot c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1512+8 ≤ 1768; decide) p

theorem scratch_inside {base : Val} (c : Invocation base) (p : Val) :
    (scratch c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1520+192 ≤ 1768; decide) p

theorem affine_stack_scratch {base : Val} (c : Invocation base) :
    (affineFrame c.cpu).Disjoint (scratch c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 0+1512 ≤ 1520; decide)
    (by change 1520+192 ≤ 1768; decide)

theorem affine_stack_callSlot {base : Val} (c : Invocation base) :
    (affineFrame c.cpu).Disjoint (callSlot c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 0+1512 ≤ 1512; decide)
    (by change 1512+8 ≤ 1768; decide)

theorem scratch_callSlot {base : Val} (c : Invocation base) :
    (callSlot c.cpu).Disjoint (scratch c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 1512+8 ≤ 1520; decide)
    (by change 1520+192 ≤ 1768; decide)

theorem affine_multiply_agrees {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s)
    (op : Crypto.BlsFp2MulStandard.Operation) :
    Crypto.BlsG2Affine.X86_64.multiplyPool s op = affineMultiplyPool base c.cpu op := by
  unfold Crypto.BlsG2Affine.X86_64.multiplyPool affineMultiplyPool Crypto.BlsG2Affine.X86_64.anchor withCode
  rw [e.pc]
  rfl

theorem affine_square_agrees {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s)
    (op : Crypto.BlsFp2SquareStandard.Operation) :
    Crypto.BlsG2Affine.X86_64.squarePool s op = affineSquarePool base c.cpu op := by
  unfold Crypto.BlsG2Affine.X86_64.squarePool affineSquarePool Crypto.BlsG2Affine.X86_64.anchor withCode
  rw [e.pc]
  rfl

theorem affine_const_member {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) (p : Val) :
    Crypto.BlsG2Affine.X86_64.constants s p → constantMember base c.cpu p := by
  intro h
  refine .inr (.inr (.inr (.inr ?_)))
  unfold Crypto.BlsG2Affine.X86_64.constants Crypto.BlsG2Affine.X86_64.inverseConstants at h ⊢
  rw [affine_inverse_address e] at h
  simp only [affine_multiply_agrees e, affine_square_agrees e] at h
  exact h

theorem affine_code_region {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s)
    (i : Crypto.BlsG2Affine.X86_64.Image) :
    i.region s = (Image.affine i).extent c.cpu base :=
  congrArg (fun p => Region.mk p (byteLength i.bytes)) (affine_image_address e.pc i)

theorem affine_child_exec {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s)
    (i : Crypto.BlsG2Affine.X86_64.Image) :
    Crypto.Poly1305.X86_64.CodeAuthority i.bytes (i.address s)
      (childAuthority c.authority (Crypto.BlsG2Affine.X86_64.scope s)) := by
  refine ⟨?_,fun p h write => c.wx p h.1 write.1⟩
  intro off fits
  have eq := affine_image_address (origin := c.cpu) e.pc i
  rw [eq]
  have grant := (c.rights (.affine i)).code off fits
  refine ⟨grant.1,grant.2,.inl (.inl ⟨i,?_⟩)⟩
  rw [affine_code_region e i]
  exact caller_region_contains_offset _ (c.valid (.affine i)) _ fits

end Crypto.BlsPsi2.X86_64.ADX
