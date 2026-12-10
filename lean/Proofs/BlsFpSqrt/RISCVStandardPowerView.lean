import Proofs.BlsFpPow.RISCVStandardLinkedSail
import Proofs.BlsFpSqrt.RISCVStandardViewOps

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Access Addr CPU Memory MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (OperandMemory ChunkCodePlacement)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem restricted_scope restricted_read8 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

theorem widen_data (scope : BorrowScope) (m : Memory) (a : Access)
    (grant : a.permitted (restrictMem scope m) = true) : a.permitted m = true := by
  have right := permitted_access_borrow (restricted_scope scope m) a grant
  cases a with
  | fetch address n =>
    have held : ∀ i < n, scope.protected (address + BitVec.ofNat 64 i) :=
      fun i hi => right.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_exec held] using grant
  | read address width =>
    have held : ∀ i < width.bytes, scope.protected (address + BitVec.ofNat 64 i) :=
      fun i hi => right.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_read held] using grant
  | write address width =>
    have held : ∀ i < width.bytes, scope.exclusive (address + BitVec.ofNat 64 i) :=
      fun i hi => right.2.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_write held] using grant

private theorem widen_loaded (scope : BorrowScope) {m : Memory} {p : Addr} {bytes : List (Array UInt8)}
    (code : Crypto.Keccak256.CodeLoaded (fun a => UInt8.ofBitVec ((restrictMem scope m).read8 a)) p bytes) :
    Crypto.Keccak256.CodeLoaded (fun a => UInt8.ofBitVec (m.read8 a)) p bytes := by
  intro i hi
  simpa only [restricted_read8] using code i hi

private theorem widen_placement (scope : BorrowScope) {m : Memory} {p : Addr} {bytes : List (Array UInt8)}
    (given : ChunkCodePlacement bytes p (restrictMem scope m)) :
    ChunkCodePlacement bytes p m := by
  refine ⟨given.window, ?_, given.packed⟩
  have held (i : Nat) (hi : i < byteLength bytes + 2) : scope.protected (p + BitVec.ofNat 64 i) :=
    (restricted_scope scope m).exec _ ((allPerm_true_iff _ _ _ _).mp given.executable i hi)
  simpa only [restricted_exec held] using given.executable

private theorem pow_step_view (scope : BorrowScope) (op : Crypto.BlsFpPow.RISCV64.Op) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | core op => exact Crypto.BlsFpSqrt.RISCV64.ViewOps.step_view scope (.core op) s
  | shiftNibble => rfl
  | branchSigned =>
    simp only [Crypto.BlsFpPow.RISCV64.Op.step, view_register]
    split <;> rfl

private theorem pow_access_view (scope : BorrowScope) (op : Crypto.BlsFpPow.RISCV64.Op) (s : CPU) :
    op.accesses (view scope s) = op.accesses s :=
  op.accesses_agree (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩

private theorem pow_frame (scope : BorrowScope) (s : CPU) (op : Crypto.BlsFpPow.RISCV64.Op)
    (rights : ∀ a ∈ op.accesses s, CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op => exact Crypto.BlsFpSqrt.RISCV64.ViewOps.op_frame scope s (.core op) rights p outside
  | shiftNibble => rfl
  | branchSigned => simp only [Crypto.BlsFpPow.RISCV64.Op.step]; split <;> rfl

private theorem restore_pow_wrapper {scope : BorrowScope} {base : Addr} {small output : CPU}
    {events : List (List Access)} (walk : Crypto.BlsFpPow.RISCV64.Standard.Serial base small events output)
    (actual : CPU) (same : small = view scope actual) :
    ∃ out, Crypto.BlsFpPow.RISCV64.Standard.Serial base actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction walk generalizing actual with
  | nil => exact ⟨actual, .nil _, same, fun _ _ => rfl⟩
  | @step small out op off tail decoded pc code placed operand _ ih =>
    subst small
    rw [pow_access_view] at operand
    have realOperand : OperandMemory actual (op.accesses actual) := by
      refine ⟨List.all_eq_true.mpr ?_, operand.placed⟩
      intro a hit
      exact widen_data scope actual.mem a (List.all_eq_true.mp operand.permitted a hit)
    obtain ⟨final, rest, equal, frame⟩ := ih (op.step actual) (pow_step_view scope op actual)
    have rights (a : Access) (hit : a ∈ op.accesses actual) :=
      permitted_access_borrow (restricted_scope scope actual.mem) a (List.all_eq_true.mp operand.permitted a hit)
    rw [pow_access_view]
    exact ⟨final, .step decoded pc (widen_loaded scope code) (widen_placement scope placed) realOperand rest, equal,
      fun p away => (frame p away).trans (pow_frame scope actual op rights p away)⟩

private theorem restore_poly {scope : BorrowScope} {base : Addr} {bytes : List (Array UInt8)}
    {small output : CPU} {ops : List Crypto.Poly1305.RISCV64.Op} {events : List (List Access)}
    (walk : Crypto.Poly1305.RISCV64.Replay bytes base small ops events output)
    (actual : CPU) (same : small = view scope actual) :
    ∃ out, Crypto.Poly1305.RISCV64.Replay bytes base actual ops events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction walk generalizing actual with
  | nil => exact ⟨actual, .nil _, same, fun _ _ => rfl⟩
  | @step small out op rest events fetched allowed walk ih =>
    subst small
    have access : op.accesses (view scope actual) = op.accesses actual :=
      Crypto.BlsFpSqrt.RISCV64.ViewOps.accesses_view scope (.core op) actual
    rw [access] at allowed
    have grant : (op.accesses actual).all (Access.permitted actual.mem) = true :=
      List.all_eq_true.mpr (fun a hit => widen_data scope actual.mem a (List.all_eq_true.mp allowed a hit))
    have loaded : Crypto.Poly1305.RISCV64.fetch bytes base (view scope actual) =
        Crypto.Poly1305.RISCV64.fetch bytes base actual := by
      unfold Crypto.Poly1305.RISCV64.fetch
      simp only [view_pc, view_mem]
      congr 1
      funext i
      congr 1
      unfold Crypto.Keccak256.fetchBytes
      apply congrArg List.toArray
      apply List.map_congr_left
      intro j _
      exact congrArg UInt8.ofBitVec (restricted_read8 scope actual.mem _)
    rw [loaded] at fetched
    obtain ⟨final, path, equal, frame⟩ :=
      ih (op.step actual) (Crypto.BlsFpSqrt.RISCV64.ViewOps.step_view scope (.core op) actual)
    have rights (a : Access) (hit : a ∈ op.accesses actual) :=
      permitted_access_borrow (restricted_scope scope actual.mem) a (List.all_eq_true.mp allowed a hit)
    rw [access]
    exact ⟨final, .step fetched grant path, equal,
      fun p away => (frame p away).trans (Crypto.BlsFpSqrt.RISCV64.ViewOps.op_frame scope actual (.core op) rights p away)⟩

theorem restore_power {scope : BorrowScope} {base : Addr} {small output : CPU} {events : List (List Access)}
    (walk : Crypto.BlsFpPow.RISCV64.Standard.Native base small events output) (actual : CPU)
    (same : small = view scope actual) :
    ∃ out, Crypto.BlsFpPow.RISCV64.Standard.Native base actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction walk generalizing actual with
  | done => exact ⟨actual, .done _, same, fun _ _ => rfl⟩
  | wrapper part tail ih =>
    obtain ⟨mid, first, seen, frame⟩ := restore_pow_wrapper part actual same
    obtain ⟨out, last, eq, remains⟩ := ih mid seen
    exact ⟨out, .wrapper first last, eq, fun p away => (remains p away).trans (frame p away)⟩
  | product code placement part tail ih =>
    obtain ⟨mid, first, seen, frame⟩ := restore_poly part actual same
    obtain ⟨out, last, eq, remains⟩ := ih mid seen
    rw [same] at code placement
    exact ⟨out, .product (widen_loaded scope code) (widen_placement scope placement) first last, eq,
      fun p away => (remains p away).trans (frame p away)⟩

end Crypto.BlsFpSqrt.RISCV64.Standard
