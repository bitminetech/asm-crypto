import Proofs.BlsFpSqrt.ARMStandardSquareRegions
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpMul.ARM64.StandardCall (mulScope fieldRegion stackRegion resultAddr leftAddr rightAddr)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem)
noncomputable def squareScope (base : Address) (s : State) : BorrowScope := mulScope (mulAt base) (squareEntry s)
noncomputable def narrowedSquare (base : Address) (s : State) : State := view (squareScope base s) (squareEntry s)

theorem square_view_scope (base : Address) (sc : BorrowScope) (s : State) :
    mulScope base (view sc s) = mulScope base s := by
  unfold mulScope resultAddr leftAddr rightAddr stackRegion Crypto.BlsFpMul.ARM64.frameAddress
  simp only [view_reg, view_sp]

theorem square_scoped (base : Address) (s : State) :
    ScopedPermissions (mulScope (mulAt base) (narrowedSquare base s)) (narrowedSquare base s).mem := by
  unfold narrowedSquare
  rw [square_view_scope, view_mem]
  exact view_scoped _ _

theorem square_view_result (base : Address) (s : State) :
    fieldRegion (resultAddr (narrowedSquare base s)) = fieldRegion (resultAddr (squareEntry s)) := by
  unfold narrowedSquare resultAddr
  rw [view_reg]

theorem square_view_left (base : Address) (s : State) :
    fieldRegion (leftAddr (narrowedSquare base s)) = fieldRegion (leftAddr (squareEntry s)) := by
  unfold narrowedSquare leftAddr
  rw [view_reg]

theorem square_view_right (base : Address) (s : State) :
    fieldRegion (rightAddr (narrowedSquare base s)) = fieldRegion (rightAddr (squareEntry s)) := by
  unfold narrowedSquare rightAddr
  rw [view_reg]

theorem square_view_stack (base : Address) (s : State) :
    stackRegion (narrowedSquare base s) = stackRegion (squareEntry s) := by
  unfold narrowedSquare stackRegion Crypto.BlsFpMul.ARM64.frameAddress
  rw [view_sp]
end Crypto.BlsFpSqrt.ARM64.Standard
