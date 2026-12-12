import Proofs.KzgRootsOfUnity.Qualified.RISCVFinish
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.BlsFp6Mul.RISCV64 (view view_pc view_mem view_register restrictMem restricted_scope restricted_read8
  restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength fetchBytes)

open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)

theorem Invocation.borrowed {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) :
    ScopedInvocation base (view (scope base s order) s) order := by
  let sc := scope base s order
  have limits := restricted_scope sc s.mem
  refine ⟨{ c with
    input := (restricted_read64 _ _ _).trans c.input
    code := ?_
    exec := ?_
    stackRead := fun p h => restrict_byte_read (sc := sc) (.inr (.inl h)) (c.stackRead p h)
    stackWrite := fun p h => restrict_byte_write (sc := sc) (.inl h) (c.stackWrite p h)
    tableRead := fun p h => restrict_byte_read (sc := sc) (.inr (.inr h)) (c.tableRead p h)
    tableWrite := fun p h => restrict_byte_write (sc := sc) (.inr h) (c.tableWrite p h)
    poolRead := fun r known p h => restrict_byte_read (sc := sc) (.inl (.inr ⟨r, known, h⟩)) (c.poolRead r known p h)
    exponentBytes := fun i => (restricted_read64 _ _ _).trans (c.exponentBytes i)
    tableOne := by simpa only [view_mem, readLimbs, restricted_read64] using c.tableOne
    powerOne := by simpa only [view_mem, readLimbs, restricted_read64] using c.powerOne
    radix := by simpa only [view_mem, readLimbs, restricted_read64] using c.radix
    modulus := by simpa only [view_mem, readLimbs, restricted_read64] using c.modulus
    inverse := (restricted_read64 _ _ _).trans c.inverse
    }, limits⟩
  · constructor
    · intro r j fits
      simpa only [readCode, view_mem, restricted_read8] using c.code.bytes r j fits
    · intro r i fits
      apply Bool.eq_false_iff.mpr
      intro write
      have atCode := caller_region_contains_offset (codeArea base r) (c.codeValid r) i (by
        change i < byteLength r.bytes + 2
        omega)
      rcases limits.write _ write with stack | table
      · exact c.stackCode r _ ⟨stack, atCode⟩
      · exact c.tableCode r _ ⟨table, atCode⟩
  · intro r
    rw [view_mem, restricted_exec]
    · exact c.exec r
    · intro i h
      exact .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeValid r) i h⟩)

private theorem fetch_view (scope : BorrowScope) (r : Routine) (base : Addr) (s : CPU) :
    r.fetch base (view scope s) = r.fetch base s := by
  unfold Routine.fetch
  simp only [view_pc, view_mem]
  have image (n : Nat) : fetchBytes (readCode (restrictMem scope s.mem)) s.pc n =
      fetchBytes (readCode s.mem) s.pc n := by
    unfold fetchBytes
    congr 1
    apply List.map_congr_left
    intro i _
    simp [readCode]
  simp only [image]

private theorem step_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | core body =>
    cases body with
    | core inner => exact Crypto.BlsFp6Mul.RISCV64.step_view _ inner s
    | shiftRight => rfl
  | shiftLeft => rfl

private theorem accesses_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.accesses (view scope s) = op.accesses s :=
  op.accesses_agree (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩

private theorem lift_permission (scope : BorrowScope) (s : CPU) (a : Access)
    (allowed : a.permitted (restrictMem scope s.mem) = true) : a.permitted s.mem = true := by
  have rights := permitted_access_borrow (restricted_scope scope s.mem) a allowed
  cases a with
  | fetch p n =>
    have held : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i) := fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_exec held] using allowed
  | read p w =>
    have held : ∀ i < w.bytes, scope.protected (p + BitVec.ofNat 64 i) := fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_read held] using allowed
  | write p w =>
    have held : ∀ i < w.bytes, scope.exclusive (p + BitVec.ofNat 64 i) := fun i hi => rights.2.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_write held] using allowed

theorem LinkedReplay.restore {base : Addr} {start result : CPU}
    {events : List (List Access)} (path : LinkedReplay base start events result)
    (scope : BorrowScope) (actual : CPU) (seen : start = view scope actual) :
    ∃ out, LinkedReplay base actual events out ∧ result = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @step start result r op events fetched allowed _ ih =>
    subst start
    rw [accesses_view, view_mem] at allowed
    rw [fetch_view] at fetched
    have broadened : (op.accesses actual).all (Access.permitted actual.mem) = true :=
      List.all_eq_true.mpr (fun a hit => lift_permission scope actual a (List.all_eq_true.mp allowed a hit))
    obtain ⟨final, replay, same, untouched⟩ := ih (op.step actual) (step_view scope op actual)
    have rights (a : Access) (hit : a ∈ op.accesses actual) :=
      permitted_access_borrow (restricted_scope scope actual.mem) a (List.all_eq_true.mp allowed a hit)
    have frame (p : Addr) (outside : ¬scope.exclusive p) : (op.step actual).mem.cells p = actual.mem.cells p := by
      cases op with
      | core body =>
        cases body with
        | core inner => exact Crypto.BlsFp6Mul.RISCV64.op_frame scope actual inner rights p outside
        | shiftRight => rfl
      | shiftLeft => rfl
    rw [accesses_view]
    exact ⟨final, .step fetched broadened replay, same, fun p outside => (untouched p outside).trans (frame p outside)⟩

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
