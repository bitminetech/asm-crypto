import Proofs.BlsPsi2.X86ScaleValues

namespace Crypto.BlsPsi2.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp2SignBit.X86_64 (childAuthority)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure ScaleWindows {base : Val} (c : Invocation base) : Prop where
  leftValid : (affineArea (scratch c.cpu).base 0).Valid
  outputValid : (temporary (pointArea c.cpu).base).Valid
  linkValid : (callSlot c.cpu).Valid
  stackValid : (scaleFrame c.cpu).Valid
  sourceInside : ∀ p, (affineArea (scratch c.cpu).base 0).Contains p → (scratch c.cpu).Contains p
  outputInside : ∀ p, (temporary (pointArea c.cpu).base).Contains p → (pointArea c.cpu).Contains p
  sourceAligned : (affineArea (scratch c.cpu).base 0).base.toNat % 8 = 0
  outputAligned : (temporary (pointArea c.cpu).base).base.toNat % 8 = 0

theorem scale_windows {base : Val} (c : Invocation base) : ScaleWindows c := by
  have scratchValid : (scratch c.cpu).Valid := regionSlice_valid _ _ _ (frame_valid c)
    (by change 1520+192 ≤ 1768; decide)
  have xy : xyArea (scratch c.cpu).base = scratch c.cpu := by rw [scratch_shape]; rfl
  have fit : (xyArea (scratch c.cpu).base).Valid := xy.symm ▸ scratchValid
  refine ⟨affine_valid fit 0,coordinate_valid c.pointValid 2,?_,?_,?_,coordinate_inside c.pointValid 2,?_,?_⟩
  · exact regionSlice_valid _ _ _ (frame_valid c) (by change 1512+8 ≤ 1768; decide)
  · exact regionSlice_valid _ _ _ (frame_valid c) (by change 1392+120 ≤ 1768; decide)
  · intro p h
    exact xy ▸ affine_inside fit 0 p h
  · change ((scratch c.cpu).base+0#64).toNat % 8 = 0
    rw [BitVec.add_zero,scratch_shape]
    have h := c.stackAvailable
    have align := c.stackAligned
    have near := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 248 (by change 1768 ≤ _ at h; omega)
    change (c.cpu.regs.get .rsp-248#64).toNat+248 = (c.cpu.regs.get .rsp).toNat at near
    change (c.cpu.regs.get .rsp-248#64).toNat % 8 = 0
    omega
  · have align := c.pointAligned
    change ((pointArea c.cpu).base+192#64).toNat % 8 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    change ((pointArea c.cpu).base.toNat+192) % 8 = 0
    omega

theorem scale_output_input {base : Val} (c : Invocation base) :
    (temporary (pointArea c.cpu).base).Disjoint (affineArea (scratch c.cpu).base 0) := by
  let w := scale_windows c
  exact fun p h => c.pointStack p ⟨w.outputInside p h.1,scratch_inside c p (w.sourceInside p h.2)⟩

theorem scale_code_region {base : Val} {c : Invocation base} {s t : Cpu} (e : ScaleEntry c s t)
    (i : Crypto.BlsFp2MulFp.X86_64.Image) :
    Crypto.BlsFp2MulFp.X86_64.imageRegion t i = (Image.scale i).extent c.cpu base :=
  congrArg (fun p => Region.mk p (byteLength i.bytes)) (scale_image_address e.pc i)

theorem scale_placement {base : Val} {c : Invocation base} {s t : Cpu} (e : ScaleEntry c s t) :
    Crypto.BlsFp2MulFp.X86_64.Placed t t (childAuthority c.authority (Crypto.BlsFp2MulFp.X86_64.parameters t)) := by
  refine ⟨?_,?_⟩
  · intro i
    rw [scale_image_address (origin := c.cpu) e.pc]
    exact e.code (.scale i)
  · intro i
    refine ⟨?_,fun p exec written => c.wx p exec.1 written.1⟩
    intro off fits
    have addr := scale_image_address (origin := c.cpu) e.pc i
    have code := (c.rights (.scale i)).code off fits
    rw [addr]
    refine ⟨code.1,code.2,.inl (.inl ⟨i,?_⟩)⟩
    rw [scale_code_region e i]
    exact caller_region_contains_offset _ (c.valid (.scale i)) off fits

end Crypto.BlsPsi2.X86_64
