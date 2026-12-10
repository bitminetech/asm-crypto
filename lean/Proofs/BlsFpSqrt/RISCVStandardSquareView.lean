import Proofs.BlsFpSqrt.RISCVStandardSquareGeometry

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restricted_scope)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register view_mem)
open Crypto.BlsFpMul.RISCV64.StandardCall (scope leftRegion rightRegion resultRegion constantRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack)

def squareScope (base : Addr) (s : CPU) : BorrowScope := Crypto.BlsFpMul.RISCV64.StandardCall.scope (calleeBase base 1) (squareEntry base s)
noncomputable def narrowedSquare (base : Addr) (s : CPU) : CPU := view (squareScope base s) (squareEntry base s)

theorem square_view_scope (base : Addr) (sc : BorrowScope) (s : CPU) :
    Crypto.BlsFpMul.RISCV64.StandardCall.scope base (view sc s) = Crypto.BlsFpMul.RISCV64.StandardCall.scope base s := by
  unfold Crypto.BlsFpMul.RISCV64.StandardCall.scope leftRegion rightRegion resultRegion constantRegion stackRegion savedStack
    Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress
  simp only [view_register, Crypto.BlsFpSqrt.RISCV64.ViewOps.view_pc]

theorem square_scoped (base : Addr) (s : CPU) :
    Crypto.HMACSHA256.RISCV64.ScopedPermissions (Crypto.BlsFpMul.RISCV64.StandardCall.scope (calleeBase base 1) (narrowedSquare base s))
      (narrowedSquare base s).mem := by
  unfold narrowedSquare
  rw [square_view_scope, view_mem]
  exact restricted_scope _ _


theorem square_view_regions (base : Addr) (s : CPU) :
    stackRegion (narrowedSquare base s) = stackRegion (squareEntry base s) ∧
    resultRegion (narrowedSquare base s) = resultRegion (squareEntry base s) ∧
    leftRegion (narrowedSquare base s) = leftRegion (squareEntry base s) ∧
    rightRegion (narrowedSquare base s) = rightRegion (squareEntry base s) ∧
    constantRegion (narrowedSquare base s) = constantRegion (squareEntry base s) := by
  unfold narrowedSquare stackRegion savedStack resultRegion leftRegion rightRegion constantRegion
    Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress
  simp only [view_register, Crypto.BlsFpSqrt.RISCV64.ViewOps.view_pc, and_self]

end Crypto.BlsFpSqrt.RISCV64.Standard
