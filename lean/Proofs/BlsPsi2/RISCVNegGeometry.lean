import Proofs.BlsPsi2.RISCVNegEntry
import Proofs.BlsFp2NegStandard.RISCVRun

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)

def negFrame (s : CPU) : Region := regionSlice (frame s) 1536 112

structure NegGeometry {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  source : Crypto.BlsFp2NegStandard.RISCV64.left s = affineArea (scratch c.cpu).base 1
  output : Crypto.BlsFp2NegStandard.RISCV64.destination s = temporary (pointArea c.cpu).base
  table : Crypto.BlsFp2NegStandard.RISCV64.constants s = negatePool base c.cpu
  stack : Crypto.BlsFp2NegStandard.RISCV64.stack s = negFrame c.cpu
  linkAligned : (s.reg 1).toNat % 2 = 0
  stackAligned : (negFrame c.cpu).base.toNat % 8 = 0

theorem neg_geometry {base : Addr} {c : Invocation base} {s t : CPU} (e : NegEntry c s t) :
    NegGeometry c t := by
  refine ⟨congrArg (fun p => Region.mk p 96) e.src,congrArg (fun p => Region.mk p 96) e.dst,?_,?_,?_,?_⟩
  · unfold Crypto.BlsFp2NegStandard.RISCV64.constants negatePool withCode Crypto.BlsFp2NegStandard.RISCV64.calleeAddr
    rw [e.pc]
    rfl
  · change (⟨t.reg 2-112#64,112⟩ : Region) = ⟨c.cpu.reg 2-1952#64+1536#64,112⟩
    rw [e.stack]
    apply congrArg (fun p => Region.mk p 112)
    bv_omega
  · rw [e.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have align : base.toNat % 2 = 0 := (c.mapped.grants .wrapper).align
    change (base.toNat+128) % 2 = 0
    omega
  · have limit := frame_base_end (c.cpu.reg 2) 1952 c.stackAvailable
    change (c.cpu.reg 2-1952#64).toNat+1952 = (c.cpu.reg 2).toNat at limit
    have a := c.stackAligned
    change ((c.cpu.reg 2-1952#64)+1536#64).toNat % 8 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    change ((c.cpu.reg 2-1952#64).toNat+1536) % 8 = 0
    omega

theorem neg_frame_valid {base : Addr} (c : Invocation base) : (negFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1536+112 ≤ 1952; decide)

theorem neg_frame_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (negFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1536+112 ≤ 1952; decide) p

theorem neg_frame_scratch {base : Addr} (c : Invocation base) :
    (negFrame c.cpu).Disjoint (scratch c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 1536+112 ≤ 1648; decide)
    (by change 1648+192 ≤ 1952; decide)

theorem neg_image_address {origin s : CPU} {base : Addr} (pc : s.pc = Child.negate.base base)
    (i : Crypto.BlsFp2NegStandard.RISCV64.Image) :
    i.addr s = (Image.negate i).address origin base := by
  change i.addr s = i.addr (withCode origin (Child.negate.base base))
  rw [← pc]
  cases i <;> rfl

end Crypto.BlsPsi2.RISCV64
