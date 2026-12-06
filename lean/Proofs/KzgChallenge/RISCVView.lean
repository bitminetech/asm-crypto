import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.KzgChallenge.RISCVFetched

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory memoryEvent)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Poly1305.RISCV64 (Op Replay fetch)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)
open Crypto.BlsFp6Mul.RISCV64 (view view_pc view_mem restrictMem restricted_read8
  restricted_exec restricted_read restricted_write restricted_scope)

private theorem fetch_view (scope : BorrowScope) (bytes : List (Array UInt8)) (base : Addr) (s : CPU) :
    fetch bytes base (view scope s) = fetch bytes base s := by
  unfold fetch
  simp only [view_pc, view_mem]
  congr 1
  funext i
  congr 1
  unfold Crypto.Keccak256.fetchBytes
  apply congrArg List.toArray
  apply List.map_congr_left
  intro o _
  change UInt8.ofBitVec ((restrictMem scope s.mem).read8 (s.pc + BitVec.ofNat 64 o)) = _
  rw [restricted_read8]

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

theorem restore_replay {scope : BorrowScope} {bytes : List (Array UInt8)} {base : Addr}
    {small output : CPU} {ops : List Op} {events : List (List Access)}
    (path : Replay bytes base small ops events output) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Replay bytes base actual ops events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil =>
    exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @step small out op ops events fetched allowed _ ih =>
    subst small
    have touch : op.accesses (view scope actual) = op.accesses actual :=
      Crypto.BlsFp6Mul.RISCV64.accesses_view scope (.core op) actual
    rw [touch, view_mem] at allowed
    rw [fetch_view] at fetched
    have broadened : (op.accesses actual).all (Access.permitted actual.mem) = true :=
      List.all_eq_true.mpr (fun a hit => permitted_lift scope actual.mem a (List.all_eq_true.mp allowed a hit))
    obtain ⟨final, replay, same, untouched⟩ := ih (op.step actual)
      (Crypto.BlsFp6Mul.RISCV64.step_view scope (.core op) actual)
    have rights (a : Access) (h : a ∈ op.accesses actual) :=
      permitted_access_borrow (restricted_scope scope actual.mem) a (List.all_eq_true.mp allowed a h)
    rw [touch]
    exact ⟨final, .step fetched broadened replay, same,
      fun p away => (untouched p away).trans
        (Crypto.BlsFp6Mul.RISCV64.op_frame scope actual (.core op) rights p away)⟩

end Crypto.Kzg.Challenge.RISCV64
