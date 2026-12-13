import Proofs.BlsPsi2.RISCVScaleEntry
import Proofs.BlsFp6Mul.RISCVMemoryView
import Proofs.BlsFp2MulFpStandard.RISCVResources

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.BlsFpPow.RISCV64 (Window)
open Crypto.BlsFp6Mul.RISCV64 (view view_register)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)

def scaleFrame (s : CPU) : Region := regionSlice (frame s) 1536 112

abbrev scaleView (s : CPU) : CPU := s

structure ScaleGeometry {base : Addr} (c : Invocation base) (t : CPU) : Prop where
  dst : Crypto.BlsFp2MulFpStandard.RISCV64.destination (scaleView t) = temporary (pointArea c.cpu).base
  src : Crypto.BlsFp2MulFpStandard.RISCV64.left (scaleView t) = affineArea (scratch c.cpu).base 0
  scalar : Crypto.BlsFp2MulFpStandard.RISCV64.right (scaleView t) = scalarArea base
  stack : Crypto.BlsFp2MulFpStandard.RISCV64.totalStack (scaleView t) = scaleFrame c.cpu
  pool : Crypto.BlsFp2MulFpStandard.RISCV64.constants (scaleView t) = scalePool base c.cpu
  alignedSP : ((scaleView t).reg 2).toNat % 16 = 0
  alignedLink : ((scaleView t).reg 1).toNat % 2 = 0

theorem scale_geometry {base : Addr} {c : Invocation base} {s t : CPU} (e : ScaleEntry c s t) :
    ScaleGeometry c t := by
  have origin := c.stackAvailable
  change 1952 ≤ _ at origin
  have edge : (c.cpu.reg 2-304#64).toNat+304 = (c.cpu.reg 2).toNat := frame_base_end _ _ (by omega)
  have aligned := c.stackAligned
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact congrArg (fun p => Region.mk p 96) e.dst
  · change (⟨t.reg 10,96⟩ : Region) = ⟨(scratch c.cpu).base+0#64,96⟩
    rw [e.src,BitVec.add_zero]
  · exact congrArg (fun p => Region.mk p 48) e.scalar
  · change (⟨t.reg 2-112#64,112⟩ : Region) = ⟨c.cpu.reg 2-1952#64+1536#64,112⟩
    rw [e.stack]
    apply congrArg (fun p => Region.mk p 112)
    bv_omega
  · unfold Crypto.BlsFp2MulFpStandard.RISCV64.constants scalePool withCode
    change Region.mk (t.pc+_+_) 56 = _
    rw [e.pc]
    rfl
  · change (t.reg 2).toNat % 16 = 0
    rw [e.stack]
    omega
  · change (t.reg 1).toNat % 2 = 0
    rw [e.exit,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have align : base.toNat % 2 = 0 := (c.mapped.grants .wrapper).align
    change (base.toNat+88) % 2 = 0
    omega

theorem scale_frame_valid {base : Addr} (c : Invocation base) : (scaleFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1536+112 ≤ 1952; decide)

theorem scale_frame_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (scaleFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1536+112 ≤ 1952; decide) p

theorem scale_frame_scratch {base : Addr} (c : Invocation base) :
    (scaleFrame c.cpu).Disjoint (scratch c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 1536+112 ≤ 1648; decide)
    (by change 1648+192 ≤ 1952; decide)

theorem scale_image_address {origin s : CPU} {base : Addr} (pc : s.pc = Child.scale.base base)
    (i : Crypto.BlsFp2MulFpStandard.RISCV64.ImageId) :
    i.addr (scaleView s) = (Image.scale i).address origin base := by
  change i.addr s = i.addr (withCode origin (Child.scale.base base))
  rw [← pc]
  cases i <;> rfl

end Crypto.BlsPsi2.RISCV64
