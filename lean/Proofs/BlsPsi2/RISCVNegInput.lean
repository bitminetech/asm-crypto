import Proofs.BlsPsi2.RISCVNegGeometry

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp6Neg (fp2_bytes_agree readFp2)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

private theorem affine_y_reduced (p : Crypto.BlsG2Neg.Point) :
    Crypto.BlsFp6Mul.reduced (Crypto.BlsG2Affine.reference p).2 := by
  unfold Crypto.BlsG2Affine.reference
  let y := (Crypto.BlsG2Affine.decode p).toAffine.2
  exact ⟨y.c0.lt,y.c1.lt⟩

private theorem affine_y_value {base : Addr} {c : Invocation base} {s : CPU}
    (result : Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall c) s) :
    (readFp2 s.mem (affineArea (scratch c.cpu).base 1).base).canonical := by
  have addr : (Crypto.BlsG2Affine.RISCV64.layout (affineCall c).cpu).outputBase = (scratch c.cpu).base :=
    (affine_entry c).output
  have y := congrArg Prod.snd result.value
  change (readFp2 s.mem ((Crypto.BlsG2Affine.RISCV64.layout (affineCall c).cpu).outputBase+96#64)).values = _ at y
  rw [addr] at y
  change Crypto.BlsFp6Mul.reduced (readFp2 s.mem ((scratch c.cpu).base+96#64)).values
  rw [y]
  exact affine_y_reduced _

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem neg_source_value {base : Addr} {c : Invocation base} {s t out : CPU} {events}
    (prior : Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall c) s)
    (e : ScaleEntry c s t) (scale : ScaleResult c t out events) :
    let ready := x_select_ready e scale
    let entry := (neg_setup ready).2
    (Crypto.BlsFp2NegStandard.RISCV64.readCoefficients (negateCPU (selectedCPU false out)).mem
      (Crypto.BlsFp2NegStandard.RISCV64.left (negateCPU (selectedCPU false out))).base).canonical := by
  let ready := x_select_ready e scale
  let entry := (neg_setup ready).2
  let selected := selectedCPU false out
  have target : (Crypto.BlsFp2NegStandard.RISCV64.left (negateCPU selected)).base =
      (affineArea (scratch c.cpu).base 1).base := entry.src
  rw [target]
  change (readFp2 (negateCPU selected).mem (affineArea (scratch c.cpu).base 1).base).canonical
  rw [entry.mem]
  have shape : xyArea (scratch c.cpu).base = scratch c.cpu := by rw [scratch_shape]; rfl
  have affineFit : (xyArea (scratch c.cpu).base).Valid := shape.symm ▸ (scratch_window c).extent
  have fit := affine_valid affineFit 1
  have region : Crypto.BlsFp6Neg.fp2Region (affineArea (scratch c.cpu).base 1).base =
      affineArea (scratch c.cpu).base 1 := rfl
  have agree : readFp2 selected.mem (affineArea (scratch c.cpu).base 1).base =
      readFp2 s.mem (affineArea (scratch c.cpu).base 1).base := by
    apply fp2_bytes_agree _ _ (region.symm ▸ fit)
    intro p hp
    have scratchByte : (scratch c.cpu).Contains p := shape ▸ affine_inside affineFit 1 p (region ▸ hp)
    have outPoint : ¬(pointArea c.cpu).Contains p := fun h => c.pointStack p ⟨h,scratch_inside c p scratchByte⟩
    have result := (select_stage ready).2.1
    have x := select_entry ready
    have outside : 96 ≤ (p-(selectCPU false out).reg 13).toNat := by
      rw [x.dst]
      exact caller_outside_delta _ (coordinate_valid c.point.extent 0) p
        (fun h => outPoint (coordinate_inside c.point.extent 0 p h))
    let entryCPU := selectCPU false out
    let dst := entryCPU.reg 13
    let words := pickWord entryCPU (finite c.cpu)
    have written : selected.mem = Crypto.HMACSHA256.ARM64.writeWords entryCPU.mem dst words 12 := result.memory
    have keep := writeWords_outside entryCPU.mem dst words 12 p outside
    have selectEq : selected.mem.cells p = entryCPU.mem.cells p :=
      (congrArg (fun m : Arm64.Memory => m.cells p) written).trans keep
    have prepared : (selectCPU false out).mem = out.mem := (select_arguments out false).1.mem
    exact selectEq.trans ((congrArg (fun m : Arm64.Memory => m.cells p) prepared).trans
      ((scale.unchanged p (fun h => outPoint ((scale_windows c).resultInside p h))
        (fun h => scale_frame_scratch c p ⟨h,scratchByte⟩)).trans
          (congrArg (fun m : Arm64.Memory => m.cells p) e.mem)))
  rw [agree]
  exact affine_y_value prior

end Crypto.BlsPsi2.RISCV64
