import Proofs.BlsG2Compress.X86AffineGeometry
import Proofs.BlsFp2SignBit.X86StandardLinked

namespace Crypto.BlsG2Compress.X86_64

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩

open X86 Crypto.Baseline
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Keccak256 (byteLength)

theorem affine_spill_inside {base : Val} (c : Invocation base) (p : Val) :
    (affineFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 0+1512 ≤ 1784; decide) p

theorem nestedLink_inside {base : Val} (c : Invocation base) (p : Val) :
    (nestedLink c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1512+8 ≤ 1784; decide) p

theorem affineArea_inside {base : Val} (c : Invocation base) (p : Val) :
    (affineArea c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1520+192 ≤ 1784; decide) p

theorem affine_stack_affineArea {base : Val} (c : Invocation base) :
    (affineFrame c.cpu).Disjoint (affineArea c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 0+1512 ≤ 1520; decide)
    (by change 1520+192 ≤ 1784; decide)

theorem affine_stack_nestedLink {base : Val} (c : Invocation base) :
    (affineFrame c.cpu).Disjoint (nestedLink c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 0+1512 ≤ 1512; decide)
    (by change 1512+8 ≤ 1784; decide)

theorem affineArea_nestedLink {base : Val} (c : Invocation base) :
    (nestedLink c.cpu).Disjoint (affineArea c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 1512+8 ≤ 1520; decide)
    (by change 1520+192 ≤ 1784; decide)

theorem affine_const_member {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) (p : Val) :
    Crypto.BlsG2Affine.X86_64.constants s p → constantsMember base c.cpu p := by
  intro held
  apply Or.inl
  have anchorEq : (affineAnchor base c.cpu).rip = s.rip := e.pc.symm
  simpa only [Crypto.BlsG2Affine.X86_64.constants, Crypto.BlsG2Affine.X86_64.inverseConstants,
    Crypto.BlsG2Affine.X86_64.inverseBase, Crypto.BlsG2Affine.X86_64.multiplyPool,
    Crypto.BlsG2Affine.X86_64.squarePool, Crypto.BlsG2Affine.X86_64.anchor, anchorEq] using held

theorem affine_code_region {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s)
    (i : Crypto.BlsG2Affine.X86_64.Image) :
    i.region s = imageRegion base c.cpu (.affine i) :=
  congrArg (fun p => Region.mk p (byteLength i.bytes)) (affine_image_address e.pc i)

theorem affine_child_exec {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s)
    (i : Crypto.BlsG2Affine.X86_64.Image) :
    Crypto.Poly1305.X86_64.CodeAuthority i.bytes (i.address s)
      (childAuthority c.authority (Crypto.BlsG2Affine.X86_64.scope s)) := by
  refine ⟨?_,fun p h write => (c.codeRights .wrapper).separate p h.1 write.1⟩
  intro off fits
  have eq := affine_image_address (origin := c.cpu) e.pc i
  rw [eq]
  have grant := (c.codeRights (.affine i)).code off fits
  refine ⟨grant.1,grant.2,.inl (.inl ⟨i,?_⟩)⟩
  rw [affine_code_region e i]
  exact caller_region_contains_offset _ (c.validCode (.affine i)) _ fits

end Crypto.BlsG2Compress.X86_64
