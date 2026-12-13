import Proofs.BlsPsi2.X86ADXArithmetic
import Proofs.BlsPsi2.X86ADXNormalizedValue

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXPoint : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFp6MulV (representative)

private theorem no_stack {base : Val} (c : Invocation base) (y : Bool) (p : Val)
    (belongs : (selectedDst c.cpu y).Contains p) :
    ¬(frame c.cpu).Contains p :=
  fun h => c.pointStack p ⟨coordinate_inside c.pointValid _ p belongs,h⟩

private theorem no_temp {base : Val} (c : Invocation base) (y : Bool) (p : Val)
    (belongs : (selectedDst c.cpu y).Contains p) :
    ¬(temporary (pointArea c.cpu).base).Contains p :=
  fun h => temporary_disjoint c.pointValid (by cases y <;> decide) p ⟨h,belongs⟩

private theorem no_other {base : Val} (c : Invocation base) {y z : Bool} (different : y ≠ z)
    (p : Val) (belongs : (selectedDst c.cpu y).Contains p) :
    ¬(selectedDst c.cpu z).Contains p :=
  fun h => coordinate_disjoint c.pointValid (by cases y <;> cases z <;> simp_all [selectedCoordinate]) p ⟨h,belongs⟩

attribute [local irreducible] affineCPU scaledCPU selectedCPU clearedStatus negInput negOutput normalInput scaleCPU in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem outer_point {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {events : List Event} {route} (o : Outer c a r events route) :
    readState (byteView (clearedStatus (normalInput base (scaledCPU base a))).mem) (pointArea c.cpu).base =
      reference (originalPoint c.cpu) := by
  let scaled := scaledCPU base a
  let after := clearedStatus (normalInput base scaled)
  let p := originalPoint c.cpu
  have xMem : readCoordinate (byteView after.mem) (selectedDst c.cpu false).base =
      readCoordinate (byteView (selectedCPU false scaled).mem) (selectedDst c.cpu false).base := by
    apply read_agrees _ rfl (coordinate_valid c.pointValid 0)
    intro q hit
    let lift := fun w : BitVec 8 => (Arm64.Memory.ofFn (fun _ => w)).cells q
    have temp := no_temp c false q hit
    have dest := no_other c (by decide : false ≠ true) q hit
    have stack := no_stack c false q hit
    have n := normal_keeps o.normal q temp
    have y : (byteView (normalInput base scaled).mem).cells q = (byteView (negOutput base scaled).mem).cells q := by
      rw [normalInput]; exact selected_keeps o.chooseY q dest
    have neg := o.neg.outside q temp (fun h => stack (neg_frame_inside c q h))
    exact n.trans (y.trans ((congrArg lift neg).trans
      (congrArg lift (o.negEntry.outside q (fun h => stack (callSlot_inside c q h))))))
  have yTail : readCoordinate (byteView after.mem) (selectedDst c.cpu true).base =
      readCoordinate (byteView (normalInput base scaled).mem) (selectedDst c.cpu true).base := by
    apply read_agrees _ rfl (coordinate_valid c.pointValid 1)
    intro q hit
    exact normal_keeps o.normal q (no_temp c true q hit)
  have originalY : readCoordinate (byteView (negOutput base scaled).mem) (selectedDst c.cpu true).base =
      readCoordinate (byteView scaled.mem) (selectedDst c.cpu true).base := by
    apply read_agrees _ rfl (coordinate_valid c.pointValid 1)
    intro q hit
    let lift := fun w : BitVec 8 => (Arm64.Memory.ofFn (fun _ => w)).cells q
    have temp := no_temp c true q hit
    have stack := no_stack c true q hit
    have neg := o.neg.outside q temp (fun h => stack (neg_frame_inside c q h))
    exact (congrArg lift neg).trans
      ((congrArg lift (o.negEntry.outside q (fun h => stack (callSlot_inside c q h)))).trans
       (selected_keeps o.chooseX q (no_other c (by decide : true ≠ false) q hit)))
  have x := selected_value o.chooseX
  rw [scale_value o,scaled_original o false,old_coordinate] at x
  have y : readCoordinate (byteView (normalInput base scaled).mem) (selectedDst c.cpu true).base =
      if finite c.cpu then negate (Crypto.BlsG2Affine.reference p).2 else representative p.y := by
    rw [normalInput,selected_value o.chooseY,negated_value o,originalY,scaled_original o true,old_coordinate]
    rfl
  have z := normalized_value o
  have pair := congrArg₂ Prod.mk (xMem.trans x) (congrArg₂ Prod.mk (yTail.trans y) z)
  rw [← plan_eq_reference p c.canonicalPoint]
  unfold readState plan
  change (readCoordinate (byteView after.mem) (selectedDst c.cpu false).base,
    readCoordinate (byteView after.mem) (selectedDst c.cpu true).base,
    readCoordinate (byteView after.mem) (temporary (pointArea c.cpu).base).base) = _
  rw [pair]
  have finite_case : finite c.cpu = !(atInfinity p) := rfl
  rw [finite_case]
  cases atInfinity p <;> cases Crypto.BlsG2Affine.reference p <;> rfl

end Crypto.BlsPsi2.X86_64.ADX
