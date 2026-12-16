import Proofs.KzgFft.RISCVReplay
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.Kzg.Fft.RISCV64.Linked
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Memory Access memoryEvent)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read restricted_write restricted_exec restricted_read8)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem step_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | shiftLeft => rfl
  | core op => cases op with
    | core op => exact Crypto.BlsFp6Mul.RISCV64.step_view scope op s
    | shiftRight => rfl

private theorem accesses_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.accesses (view scope s) = op.accesses s :=
  op.accesses_agree (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩

private theorem fetch_view {I : Type} (scope : BorrowScope) (images : Images I) (r : I) (s : CPU) :
    images.fetch r (view scope s) = images.fetch r s := by
  unfold Images.fetch
  simp only [Crypto.BlsFp6Mul.RISCV64.view_pc, Crypto.BlsFp6Mul.RISCV64.view_mem]
  congr 1
  funext op
  congr 1
  unfold Crypto.Keccak256.fetchBytes
  apply congrArg List.toArray
  apply List.map_congr_left
  intro o _
  change UInt8.ofBitVec ((restrictMem scope s.mem).read8 (s.pc + BitVec.ofNat 64 o)) = _
  rw [restricted_read8]; rfl

private theorem permitted_lift (scope : BorrowScope) (m : Memory) (a : Access)
    (granted : a.permitted (restrictMem scope m) = true) : a.permitted m = true := by
  have rights := permitted_access_borrow (restricted_scope scope m) a granted
  cases a with
  | fetch p n =>
    have read : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_exec read] using granted
  | read p w =>
    have read : ∀ i < w.bytes, scope.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_read read] using granted
  | write p w =>
    have written : ∀ i < w.bytes, scope.exclusive (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.2.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_write written] using granted

private theorem op_frame (scope : BorrowScope) (s : CPU) (op : Op)
    (rights : ∀ a ∈ op.accesses s, Crypto.Baseline.CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | shiftLeft => rfl
  | core op => cases op with
    | core op => exact Crypto.BlsFp6Mul.RISCV64.op_frame scope s op rights p outside
    | shiftRight => rfl

theorem restore_replay {I : Type} {images : Images I} {scope : BorrowScope}
    {small output : CPU} {events : List (List Access)}
    (path : Replay images small events output) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Replay images actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @step small out r op events fetched allowed _ ih =>
    subst small
    rw [accesses_view, Crypto.BlsFp6Mul.RISCV64.view_mem] at allowed
    rw [fetch_view] at fetched
    have broadened : (op.accesses actual).all (Access.permitted actual.mem) = true :=
      List.all_eq_true.mpr (fun a hit => permitted_lift scope actual.mem a (List.all_eq_true.mp allowed a hit))
    obtain ⟨final, replay, same, untouched⟩ := ih (op.step actual) (step_view scope op actual)
    have rights (a : Access) (h : a ∈ op.accesses actual) :=
      permitted_access_borrow (restricted_scope scope actual.mem) a (List.all_eq_true.mp allowed a h)
    rw [accesses_view]
    refine ⟨final, .step fetched broadened replay, same, ?_⟩
    intro p away
    exact (untouched p away).trans (op_frame scope actual op rights p away)

#print axioms restore_replay
end Crypto.Kzg.Fft.RISCV64.Linked
