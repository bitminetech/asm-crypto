import Proofs.BlsPsi2.X86ScaleEntry

namespace Crypto.BlsPsi2.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.Keccak256 (byteLength)

def scaleFrame (s : Cpu) : Region := regionSlice (frame s) 1392 120

structure ScaleGeometry {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  input : Crypto.BlsFp2MulFp.X86_64.inputRegion s = affineArea (scratch c.cpu).base 0
  output : Crypto.BlsFp2MulFp.X86_64.outputRegion s = temporary (pointArea c.cpu).base
  stack : Crypto.BlsFp2MulFp.X86_64.stackRegion s = scaleFrame c.cpu
  scalar : Crypto.BlsFp2MulFp.X86_64.scalarRegion s = scalarArea base
  link : Crypto.BlsFp2MulFp.X86_64.linkRegion s = callSlot c.cpu
  pool : Crypto.BlsFp2MulFp.X86_64.poolRegion s = scalePool base c.cpu
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8

theorem scale_geometry {base : Val} {c : Invocation base} {s t : Cpu} (e : ScaleEntry c s t) :
    ScaleGeometry c t := by
  refine ⟨?_,congrArg (fun p => Region.mk p 96) e.destination,?_,congrArg (fun p => Region.mk p 48) e.scalar,
    congrArg (fun p => Region.mk p 8) e.rsp,?_,?_⟩
  · change (⟨t.regs.get .rsi,96⟩ : Region) = ⟨(scratch c.cpu).base+0#64,96⟩
    rw [e.source,BitVec.add_zero]
  · change (⟨t.regs.get .rsp-120#64,120⟩ : Region) =
      ⟨c.cpu.regs.get .rsp-1768#64+1392#64,120⟩
    rw [e.rsp,callSlot_start]
    apply congrArg (fun p => Region.mk p 120)
    bv_omega
  · unfold scalePool withCode Crypto.BlsFp2MulFp.X86_64.poolRegion Crypto.BlsFp2MulFp.X86_64.Image.address
    rw [e.pc]
  · rw [e.rsp,callSlot_start,BitVec.sub_sub]
    have endFrame := frame_base_end (c.cpu.regs.get .rsp) 256
      (by have h := c.stackAvailable; change 1768 ≤ _ at h; omega)
    have a := c.stackAligned
    change (c.cpu.regs.get .rsp-256#64).toNat+256 = (c.cpu.regs.get .rsp).toNat at endFrame
    change (c.cpu.regs.get .rsp-256#64).toNat % 16 = 8
    omega

theorem scaleFrame_inside {base : Val} (c : Invocation base) (p : Val) :
    (scaleFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1392+120 ≤ 1768; decide) p

theorem scaleFrame_callSlot {base : Val} (c : Invocation base) :
    (scaleFrame c.cpu).Disjoint (callSlot c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 1392+120 ≤ 1512; decide)
    (by change 1512+8 ≤ 1768; decide)

theorem scaleFrame_scratch {base : Val} (c : Invocation base) :
    (scaleFrame c.cpu).Disjoint (scratch c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 1392+120 ≤ 1520; decide)
    (by change 1520+192 ≤ 1768; decide)

theorem scale_image_address {origin s : Cpu} {base : Val} (pc : s.rip = Child.scale.base base)
    (i : Crypto.BlsFp2MulFp.X86_64.Image) :
    i.address s = (Image.scale i).address origin base := by
  change i.address s = i.address (withCode origin (Child.scale.base base))
  rw [← pc]
  cases i <;> rfl

end Crypto.BlsPsi2.X86_64
