import Proofs.BlsPsi.X86ADXAffineFacts
import Proofs.BlsG2Affine.X86Paired
import Proofs.BlsPsi2.ARMAffineStage

namespace Crypto.BlsPsi.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.BlsPsi2 (stateArea xyArea)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)

structure AffineGeometry {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  input : Crypto.BlsG2Affine.X86_64.inputArea s = pointArea c.cpu
  output : Crypto.BlsG2Affine.X86_64.outputArea s = affineScratch c.cpu
  incoming : Crypto.BlsG2Affine.X86_64.incoming s = callSlot c.cpu
  frame : Crypto.BlsG2Affine.X86_64.frame s = affineFrame c.cpu
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  stackAvailable : 1512 ≤ (s.regs.get .rsp).toNat

theorem affine_geometry {base : Val} {c : Invocation base} {s : Cpu}
    (e : AffineEntry c s) : AffineGeometry c s := by
  have room := c.stackAvailable
  change 1864 ≤ _ at room
  have old := c.stackAligned
  have endSlot :
      (c.cpu.regs.get .rsp-352#64).toNat + 352 = (c.cpu.regs.get .rsp).toNat :=
    frame_base_end _ _ (by omega)
  have whereAt : s.regs.get .rsp = c.cpu.regs.get .rsp-352#64 := by
    rw [e.stack,callSlot_start,BitVec.sub_sub]
    rfl
  refine ⟨congrArg stateArea e.input,congrArg xyArea e.output,
    congrArg (fun p => Region.mk p 8) e.stack,?_,?_,?_⟩
  · change (⟨s.regs.get .rsp-1512#64,1512⟩ : Region) =
      ⟨c.cpu.regs.get .rsp-1864#64+0#64,1512⟩
    rw [whereAt,BitVec.sub_sub,BitVec.add_zero]
    rfl
  · rw [whereAt]
    omega
  · rw [whereAt]
    omega

theorem affine_image_address {origin s : Cpu} {base : Val}
    (pc : s.rip = Child.affine.base base) (i : Crypto.BlsG2Affine.X86_64.Image) :
    i.address s = (Image.affine i).address origin base := by
  change i.address s = i.address (withCode origin (Child.affine.base base))
  rw [← pc]
  cases i <;> rfl

theorem affine_inverse_address {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) :
    Crypto.BlsG2Affine.X86_64.inverseBase s = affineInverseBase base c.cpu := by
  unfold Crypto.BlsG2Affine.X86_64.inverseBase Crypto.BlsG2Affine.X86_64.anchor
    affineInverseBase withCode
  rw [e.pc]
  rfl

theorem affine_input_value {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) :
    Crypto.BlsG2Affine.X86_64.inputPoint s = Crypto.BlsPsi2.readPoint (byteView c.cpu.mem) (pointArea c.cpu).base := by
  change Crypto.BlsPsi2.readPoint (byteView s.mem) (s.regs.get .rdi) = _
  rw [e.input]
  apply Crypto.BlsPsi2.ARM64.point_agree c.pointValid
  intro p held
  have same := e.unchanged p (fun stack => c.pointStack p ⟨held,stack⟩)
  exact congrArg (fun b => some (none,b)) same

end Crypto.BlsPsi.X86_64.ADX
