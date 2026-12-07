import Proofs.BlsPsi2.RISCVArithmetic
import Proofs.BlsG2Double.Representation

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.BlsFp6MulV (representative)

private theorem old_coordinate (s : CPU) (y : Bool) :
    readCoordinate s.mem (selectedDst s y).base =
      representative (if y then (originalPoint s).y else (originalPoint s).x) := by
  cases y <;> exact (Crypto.BlsG2Double.bytes_value _).symm

private theorem no_stack {base : Addr} (c : Invocation base) (y : Bool) (p : Addr)
    (belongs : (selectedDst c.cpu y).Contains p) :
    ¬(frame c.cpu).Contains p :=
  fun h => c.pointStack p ⟨coordinate_inside c.point.extent _ p belongs,h⟩

private theorem no_temp {base : Addr} (c : Invocation base) (y : Bool) (p : Addr)
    (belongs : (selectedDst c.cpu y).Contains p) :
    ¬(temporary (pointArea c.cpu).base).Contains p :=
  fun h => temporary_disjoint c.point.extent (by cases y <;> decide) p ⟨h,belongs⟩

private theorem no_other {base : Addr} (c : Invocation base) {y z : Bool} (different : y ≠ z)
    (p : Addr) (belongs : (selectedDst c.cpu y).Contains p) :
    ¬(selectedDst c.cpu z).Contains p :=
  fun h => coordinate_disjoint c.point.extent (by cases y <;> cases z <;> simp_all [outputCoordinate]) p ⟨h,belongs⟩

attribute [local irreducible] affineCPU selectedCPU normalizedCPU negInput negOutput normalizedInput scaleCPU in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem outer_point {base : Addr} {c : Invocation base} {a u : CPU}
    (l : AffineResult (affineCall c) a) (o : Outer c a u) :
    readState (normalizedCPU (normalizedInput u)).mem (pointArea c.cpu).base =
      reference (originalPoint c.cpu) := by
  let after := normalizedCPU (normalizedInput u)
  let p := originalPoint c.cpu
  have xMem : readCoordinate after.mem (selectedDst c.cpu false).base =
      readCoordinate (selectedCPU false u).mem (selectedDst c.cpu false).base := by
    apply read_agrees _ rfl (coordinate_valid c.point.extent 0)
    intro q hit
    have temp := no_temp c false q hit
    have dest := no_other c (by decide : false ≠ true) q hit
    have stack := no_stack c false q hit
    have n := normalized_keeps o.normalTail q temp
    have y : (normalizedInput u).mem.cells q = (negOutput u).mem.cells q := by
      rw [normalizedInput]; exact select_keeps o.chooseY q dest
    have neg := o.neg.outside q temp (fun h => stack (neg_frame_inside c q h))
    exact n.trans (y.trans (neg.trans (congrArg (fun m : Arm64.Memory => m.cells q) o.negEntry.mem)))
  have yTail : readCoordinate after.mem (selectedDst c.cpu true).base =
      readCoordinate (normalizedInput u).mem (selectedDst c.cpu true).base := by
    apply read_agrees _ rfl (coordinate_valid c.point.extent 1)
    intro q hit
    exact normalized_keeps o.normalTail q (no_temp c true q hit)
  have originalY : readCoordinate (negOutput u).mem (selectedDst c.cpu true).base =
      readCoordinate u.mem (selectedDst c.cpu true).base := by
    apply read_agrees _ rfl (coordinate_valid c.point.extent 1)
    intro q hit
    have temp := no_temp c true q hit
    have stack := no_stack c true q hit
    have neg := o.neg.outside q temp (fun h => stack (neg_frame_inside c q h))
    exact neg.trans ((congrArg (fun m : Arm64.Memory => m.cells q) o.negEntry.mem).trans
      (select_keeps o.chooseX q (no_other c (by decide : true ≠ false) q hit)))
  have x := selected_value o.chooseX
  rw [scale_value l o,scaled_original l o false,old_coordinate] at x
  have y : readCoordinate (normalizedInput u).mem (selectedDst c.cpu true).base =
      if finite c.cpu then negate (Crypto.BlsG2Affine.reference p).2 else representative p.y := by
    rw [normalizedInput,selected_value o.chooseY,negated_value l o,originalY,scaled_original l o true,old_coordinate]
    rfl
  have z := normalized_value o.beforeNormal.ctx o.normalTail
  have pair := congrArg₂ Prod.mk (xMem.trans x) (congrArg₂ Prod.mk (yTail.trans y) z)
  rw [← plan_eq_reference p c.canonical]
  unfold readState plan
  change (readCoordinate after.mem (selectedDst c.cpu false).base,
    readCoordinate after.mem (selectedDst c.cpu true).base,
    readCoordinate after.mem (temporary (pointArea c.cpu).base).base) = _
  rw [pair]
  have finite_case : finite c.cpu = !(atInfinity p) := rfl
  rw [finite_case]
  cases atInfinity p <;> cases Crypto.BlsG2Affine.reference p <;> rfl

end Crypto.BlsPsi2.RISCV64
