import Proofs.Secp256k1PointAffine.RISCVLinked
import Proofs.BlsFpSqrt.RISCVPowerView

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.Linked (Images Replay ExtendedOp)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restrictMem restricted_scope restricted_read8)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)
open Crypto.BlsFpSqrt.RISCV64 (widen_data)

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private theorem step_view (scope : BorrowScope) (op : ExtendedOp) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | core op => exact Crypto.BlsFp6Mul.RISCV64.step_view scope op s
  | shiftRight => rfl

private theorem accesses_view (scope : BorrowScope) (op : ExtendedOp) (s : CPU) :
    op.accesses (view scope s) = op.accesses s := by
  cases op with
  | core op => exact Crypto.BlsFp6Mul.RISCV64.accesses_view scope op s
  | shiftRight => rfl

private theorem op_frame (scope : BorrowScope) (s : CPU) (op : ExtendedOp)
    (rights : ∀ a ∈ op.accesses s, CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op => exact Crypto.BlsFp6Mul.RISCV64.op_frame scope s op rights p outside
  | shiftRight => rfl

private theorem fetch_view {Image : Type} (images : Images Image) (image : Image)
    (scope : BorrowScope) (s : CPU) : images.fetch image (view scope s) = images.fetch image s := by
  unfold Images.fetch
  simp only [view_pc, view_mem]
  congr 1
  funext op
  congr 1
  unfold Crypto.Keccak256.fetchBytes
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i _
  exact congrArg UInt8.ofBitVec (restricted_read8 scope s.mem _)

theorem restore_power_view {Image : Type} {images : Images Image} {scope : BorrowScope}
    {small output : CPU} {events : List (List Access)}
    (path : Replay images small events output) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Replay images actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @step small out image op events fetched allowed _ ih =>
    subst small
    rw [accesses_view, view_mem] at allowed
    rw [fetch_view] at fetched
    have broadened : (op.accesses actual).all (Access.permitted actual.mem) = true :=
      List.all_eq_true.mpr (fun a hit => widen_data scope actual.mem a (List.all_eq_true.mp allowed a hit))
    obtain ⟨final, replay, same, untouched⟩ := ih (op.step actual) (step_view scope op actual)
    have rights (a : Access) (h : a ∈ op.accesses actual) :=
      permitted_access_borrow (restricted_scope scope actual.mem) a (List.all_eq_true.mp allowed a h)
    rw [accesses_view]
    exact ⟨final, .step fetched broadened replay, same,
      fun p away => (untouched p away).trans (op_frame scope actual op rights p away)⟩

end Crypto.Secp256k1.PointAffine.RISCV64
