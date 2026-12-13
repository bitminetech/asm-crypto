import Proofs.BlsPsi2.X86ADXNegEntry

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.Keccak256 (byteLength)

def negFrame (s : Cpu) : Region := regionSlice (frame s) 1448 64

structure NegGeometry {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  input : Crypto.BlsFp2NegStandard.X86_64.left s = affineArea (scratch c.cpu).base 1
  output : Crypto.BlsFp2NegStandard.X86_64.destination s = temporary (pointArea c.cpu).base
  stack : Crypto.BlsFp2NegStandard.X86_64.scratch s = negFrame c.cpu
  link : Crypto.BlsFp2NegStandard.X86_64.outerLink s = callSlot c.cpu
  pool : Crypto.BlsFp2NegStandard.X86_64.modulusTable s = negatePool base c.cpu
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8

theorem neg_geometry {base : Val} {c : Invocation base} {s t : Cpu} (e : NegEntry c s t) :
    NegGeometry c t := by
  refine ⟨congrArg (fun p => Region.mk p 96) e.src,congrArg (fun p => Region.mk p 96) e.dst,
    ?_,congrArg (fun p => Region.mk p 8) e.stack,?_,?_⟩
  · change (⟨t.regs.get .rsp-64#64,64⟩ : Region) = ⟨c.cpu.regs.get .rsp-1768#64+1448#64,64⟩
    rw [e.stack,callSlot_start]
    exact congrArg (fun p => Region.mk p 64) (by bv_omega)
  · unfold negatePool withCode Crypto.BlsFp2NegStandard.X86_64.modulusTable
    rw [e.pc]
  · rw [e.stack,callSlot_start,BitVec.sub_sub]
    have fin := frame_base_end (c.cpu.regs.get .rsp) 256
      (by have h := c.stackAvailable; change 1768 ≤ _ at h; omega)
    have a := c.stackAligned
    change (c.cpu.regs.get .rsp-256#64).toNat+256 = (c.cpu.regs.get .rsp).toNat at fin
    change (c.cpu.regs.get .rsp-256#64).toNat % 16 = 8
    omega

theorem neg_frame_valid {base : Val} (c : Invocation base) : (negFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1448+64 ≤ 1768; decide)

theorem neg_frame_inside {base : Val} (c : Invocation base) (p : Val) :
    (negFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1448+64 ≤ 1768; decide) p

theorem neg_frame_scratch {base : Val} (c : Invocation base) :
    (negFrame c.cpu).Disjoint (scratch c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 1448+64 ≤ 1520; decide)
    (by change 1520+192 ≤ 1768; decide)

theorem neg_frame_link {base : Val} (c : Invocation base) :
    (negFrame c.cpu).Disjoint (callSlot c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 1448+64 ≤ 1512; decide)
    (by change 1512+8 ≤ 1768; decide)

theorem neg_source_shape (s : Cpu) : xyArea (scratch s).base = scratch s := by rw [scratch_shape]; rfl

theorem neg_source_valid {base : Val} (c : Invocation base) : (affineArea (scratch c.cpu).base 1).Valid := by
  have scratchValid : (scratch c.cpu).Valid := regionSlice_valid _ _ _ (frame_valid c) (by change 1520+192 ≤ 1768; decide)
  exact affine_valid ((neg_source_shape c.cpu).symm ▸ scratchValid) 1

theorem neg_source_inside {base : Val} (c : Invocation base) (p : Val) (held : (affineArea (scratch c.cpu).base 1).Contains p) :
    (scratch c.cpu).Contains p := by
  have scratchValid : (scratch c.cpu).Valid := regionSlice_valid _ _ _ (frame_valid c) (by change 1520+192 ≤ 1768; decide)
  exact neg_source_shape c.cpu ▸ affine_inside ((neg_source_shape c.cpu).symm ▸ scratchValid) 1 p held

theorem neg_image_address {origin s : Cpu} {base : Val} (pc : s.rip = Child.negate.base base)
    (i : Crypto.BlsFp2NegStandard.X86_64.Image) :
    i.address s = (Image.negate i).address origin base := by
  change i.address s = i.address (withCode origin (Child.negate.base base))
  rw [← pc]
  cases i <;> rfl

end Crypto.BlsPsi2.X86_64.ADX
