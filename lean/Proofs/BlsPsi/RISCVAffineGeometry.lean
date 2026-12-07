import Proofs.BlsPsi.RISCVAffineEntry
import Proofs.BlsG2Affine.RISCVPaired

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.BlsPsi2 (stateArea xyArea)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFpPow.RISCV64 (Window)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.ARM64.Imported (allPerm_true_iff)

local notation "AffineInput" => Crypto.BlsG2Affine.RISCV64.inputArea
local notation "AffineOutput" => Crypto.BlsG2Affine.RISCV64.outputArea
local notation "AffineStack" => Crypto.BlsG2Affine.RISCV64.frame

structure AffineGeometry {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  input : AffineInput s = pointArea c.cpu
  output : AffineOutput s = affineScratch c.cpu
  frame : AffineStack s = affineFrame c.cpu
  stackAligned : (s.reg 2).toNat % 16 = 0
  stackAvailable : Crypto.BlsG2Affine.RISCV64.stackBytes ≤ (s.reg 2).toNat
  continuation : (s.reg 1).toNat % 2 = 0

theorem affine_geometry {base : Addr} {c : Invocation base} {s : CPU}
    (entry : AffineEntry c s) : AffineGeometry c s := by
  have ends := frame_base_end (c.cpu.reg 2) 400 (by have h := c.stackAvailable; change 2048 ≤ _ at h; omega)
  have old := c.stackAligned
  change (c.cpu.reg 2-400#64).toNat + 400 = (c.cpu.reg 2).toNat at ends
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact congrArg stateArea entry.input
  · rw [affine_scratch_shape]
    exact congrArg xyArea (entry.output.trans (congrArg Region.base (affine_scratch_shape c.cpu)))
  · change (⟨s.reg 2-1648#64,1648⟩ : Region) = _
    rw [entry.stack,affine_frame_shape]
    rfl
  · rw [entry.stack]
    omega
  · rw [entry.stack]
    have h := c.stackAvailable
    change 2048 ≤ _ at h
    change 1648 ≤ _
    omega
  · rw [entry.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have align : base.toNat % 2 = 0 := (c.mapped.grants .wrapper).align
    change (base.toNat+72) % 2 = 0
    omega

theorem affine_image_address {origin s : CPU} {base : Addr}
    (pc : s.pc = Child.affine.base base) (i : Crypto.BlsG2Affine.RISCV64.Image) :
    i.address s = (Image.affine i).address origin base := by
  change i.address s = i.address (withCode origin (Child.affine.base base))
  rw [← pc]
  cases i <;> rfl

theorem affine_mapping {base : Addr} {c : Invocation base} {s : CPU} (entry : AffineEntry c s) :
    Crypto.BlsG2Affine.RISCV64.Mapped s s := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [affine_image_address (origin := c.cpu) entry.pc]
    exact entry.ctx.mapped.loaded (.affine i)
  · intro i
    rw [affine_image_address (origin := c.cpu) entry.pc]
    exact (entry.ctx.mapped.sail (.affine i)).executable
  · intro i
    rw [affine_image_address (origin := c.cpu) entry.pc]
    exact (entry.ctx.mapped.grants (.affine i)).align

end Crypto.BlsPsi.RISCV64
