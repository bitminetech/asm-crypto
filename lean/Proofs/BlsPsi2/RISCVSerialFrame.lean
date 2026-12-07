import Proofs.BlsPsi2.RISCVOuter
import Proofs.BlsPsi2.RISCVSavedWords

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

theorem select_keeps {base : Addr} {c : Invocation base} {y : Bool} {s : CPU}
    (before : BeforeSelect c y s) (p : Addr) (away : ¬(selectedDst c.cpu y).Contains p) :
    (selectedCPU y s).mem.cells p = s.mem.cells p := by
  have entry := select_entry before
  have out := (select_stage before).2.1
  have args := (select_arguments s y).1
  have distance := caller_outside_delta (selectedDst c.cpu y)
    (coordinate_valid c.point.extent _) p away
  have written := out.memory
  rw [entry.dst] at written
  exact (congrArg (fun m : Arm64.Memory => m.cells p) written).trans
    ((writeWords_outside _ _ _ _ _ distance).trans (congrArg (fun m : Arm64.Memory => m.cells p) args.mem))

private theorem saved_inside {base : Addr} (c : Invocation base) (p : Addr)
    (h : (savedArea c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1840+104 ≤ 1952; decide) p h

attribute [local irreducible] affineCPU in
set_option maxRecDepth 14000 in
private theorem affine_frame_keeps {base : Addr} {c : Invocation base} {affine : CPU}
    (result : AffineResult (affineCall c) affine) (p : Addr)
    (h : (savedArea c.cpu).Contains p) :
    affine.mem.cells p = (affineCPU c.cpu).mem.cells p := by
  have geometry := affine_geometry (affine_entry c)
  have basic := result.frame p
  change (¬(Crypto.BlsG2Affine.RISCV64.frame (affineCPU c.cpu)).Contains p) →
    (¬(Crypto.BlsG2Affine.RISCV64.outputArea (affineCPU c.cpu)).Contains p) →
    affine.mem.cells p = (affineCPU c.cpu).mem.cells p at basic
  apply basic
  · rw [geometry.frame]
    exact fun a => regionSlices_disjoint _ 0 1648 1840 104 (frame_valid c)
      (by decide) (by change 1840+104 ≤ 1952; decide) p ⟨a,h⟩
  · rw [geometry.output]
    exact fun a => regionSlices_disjoint _ 1648 192 1840 104 (frame_valid c)
      (by decide) (by change 1840+104 ≤ 1952; decide) p ⟨a,h⟩

attribute [local irreducible] affineCPU selectedCPU normalizedCPU negInput negOutput normalizedInput scaleCPU in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem outer_words {base : Addr} {c : Invocation base} {affine scaled : CPU}
    (affineResult : AffineResult (affineCall c) affine) (o : Outer c affine scaled) :
    StackWords c.cpu (normalizedCPU (normalizedInput scaled)) := by
  refine preserve_words c (affine_entry_words c) ?_
  intro p h
  have outsidePoint : ¬(pointArea c.cpu).Contains p :=
    fun hp => c.pointStack p ⟨hp,saved_inside c p h⟩
  have outsideTemp : ¬(temporary (pointArea c.cpu).base).Contains p :=
    fun hp => outsidePoint (coordinate_inside c.point.extent 2 p hp)
  have outsideScale : ¬(scaleFrame c.cpu).Contains p :=
    fun hp => regionSlices_disjoint _ 1456 192 1840 104 (frame_valid c)
      (by decide) (by change 1840+104 ≤ 1952; decide) p ⟨hp,h⟩
  have outsideNeg : ¬(negFrame c.cpu).Contains p :=
    fun hp => regionSlices_disjoint _ 1536 112 1840 104 (frame_valid c)
      (by decide) (by change 1840+104 ≤ 1952; decide) p ⟨hp,h⟩
  have noSelect (y : Bool) : ¬(selectedDst c.cpu y).Contains p :=
    fun hp => outsidePoint (coordinate_inside c.point.extent _ p hp)
  let cell := fun m : Arm64.Memory => m.cells p
  have a := affine_frame_keeps affineResult p h
  have b := congrArg cell o.scaleEntry.mem
  have d := o.scale.unchanged p outsideTemp outsideScale
  have e := select_keeps o.chooseX p (noSelect false)
  have f := congrArg cell o.negEntry.mem
  have g := o.neg.outside p outsideTemp outsideNeg
  have i : (normalizedInput scaled).mem.cells p = (negOutput scaled).mem.cells p := by
    rw [normalizedInput]
    exact select_keeps o.chooseY p (noSelect true)
  have j := normalized_keeps o.normalTail p outsideTemp
  exact j.trans (i.trans (g.trans (f.trans (e.trans (d.trans (b.trans a))))))

end Crypto.BlsPsi2.RISCV64
