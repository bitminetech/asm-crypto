import Proofs.KzgShiftVals.RISCVLinked
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Op Replay fetch loaded)
open Crypto.BlsFp6Mul.RISCV64 (view view_pc view_mem view_register restrictMem restricted_scope
  restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

noncomputable def Invocation.borrowed {base : Addr} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu c.n
  refine { c with
    cpu := view sc c.cpu
    count := (restricted_read64 _ _ _).trans c.count
    images := ?_
    executable := ?_
    stackRead := fun p h => restrict_byte_read (sc := sc) (.inr (.inl h)) (c.stackRead p h)
    stackWrite := fun p h => restrict_byte_write (sc := sc) (.inl h) (c.stackWrite p h)
    valuesRead := fun p h => restrict_byte_read (sc := sc) (.inr (.inr h)) (c.valuesRead p h)
    valuesWrite := fun p h => restrict_byte_write (sc := sc) (.inr h) (c.valuesWrite p h)
    factorRead := fun p h => restrict_byte_read (sc := sc) (.inl (.inr (.inr (.inr (.inl h))))) (c.factorRead p h)
    countRead := fun p h => restrict_byte_read (sc := sc) (.inl (.inr (.inr (.inr (.inr h))))) (c.countRead p h)
    poolRead := fun p h => restrict_byte_read (sc := sc) (.inl (.inr (.inl h))) (c.poolRead p h)
    oneRead := fun p h => restrict_byte_read (sc := sc) (.inl (.inr (.inr (.inl h)))) (c.oneRead p h)
    factorCanonical := by simpa only [view_mem, readLimbs, restricted_read64] using c.factorCanonical
    valuesCanonical := fun i fit => by
      simpa only [view_mem, readLimbs, restricted_read64] using c.valuesCanonical i fit
    montgomeryOne := by simpa only [view_mem, readLimbs, restricted_read64] using c.montgomeryOne
    constants := by simpa only [view_mem, readLimbs, restricted_read64] using c.constants
    inverse := (restricted_read64 _ _ _).trans c.inverse }
  · intro i
    simpa only [loaded, view_mem, restricted_read8] using c.images i
  · intro i
    rw [view_mem, restricted_exec]
    · exact c.executable i
    · intro j fit
      exact .inl (.inl ⟨i, caller_region_contains_offset _ (c.imageValid i) j fit⟩)

theorem Invocation.borrowed_permissions {base : Addr} (c : Invocation base) :
    ScopedPermissions (scope base c.cpu c.n) c.borrowed.cpu.mem :=
  restricted_scope _ _

private theorem fetch_view (sc : BorrowScope) (bytes : List (Array UInt8)) (base : Addr) (s : CPU) :
    fetch bytes base (view sc s) = fetch bytes base s := by
  unfold fetch
  simp only [view_pc, view_mem]
  congr 1
  funext i
  congr 1
  unfold Crypto.Keccak256.fetchBytes
  apply congrArg List.toArray
  apply List.map_congr_left
  intro o _
  change UInt8.ofBitVec ((restrictMem sc s.mem).read8 (s.pc + BitVec.ofNat 64 o)) = _
  rw [restricted_read8]

private theorem lift_permission (sc : BorrowScope) (m : Arm64.Memory) (a : Access)
    (granted : a.permitted (restrictMem sc m) = true) : a.permitted m = true := by
  have rights := permitted_access_borrow (restricted_scope sc m) a granted
  cases a with
  | fetch p n =>
    have read : ∀ i < n, sc.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_exec read] using granted
  | read p w =>
    have read : ∀ i < w.bytes, sc.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_read read] using granted
  | write p w =>
    have written : ∀ i < w.bytes, sc.exclusive (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.2.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_write written] using granted

private theorem restore_block {sc : BorrowScope} {bytes : List (Array UInt8)} {base : Addr}
    {start stop : CPU} {ops : List Op} {trace : List (List Access)}
    (block : Replay bytes base start ops trace stop) (actual : CPU) (seen : start = view sc actual) :
    ∃ out, Replay bytes base actual ops trace out ∧ stop = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction block generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @step start out op ops events fetched allowed later ih =>
    subst start
    rw [fetch_view] at fetched
    have unchanged : op.accesses (view sc actual) = op.accesses actual :=
      op.accesses_agree (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩
    rw [unchanged, view_mem] at allowed
    have granted : (op.accesses actual).all (Access.permitted actual.mem) = true :=
      List.all_eq_true.mpr fun a here => lift_permission sc actual.mem a (List.all_eq_true.mp allowed a here)
    have stepped : op.step (view sc actual) = view sc (op.step actual) :=
      Crypto.BlsFp6Mul.RISCV64.step_view sc (.core op) actual
    obtain ⟨out, next, same, tail⟩ := ih (op.step actual) stepped
    have frame (p : Addr) (outside : ¬sc.exclusive p) : (op.step actual).mem.cells p = actual.mem.cells p :=
      Crypto.BlsFp6Mul.RISCV64.op_frame sc actual (.core op)
        (fun a here => permitted_access_borrow (restricted_scope sc actual.mem) a
          (List.all_eq_true.mp allowed a here)) p outside
    rw [unchanged]
    exact ⟨out, .step fetched granted next, same, fun p outside => (tail p outside).trans (frame p outside)⟩

theorem Path.restore {base : Addr} {start stop : CPU} {trace : List (List Access)}
    (path : Path base start trace stop) (sc : BorrowScope) (actual : CPU) (seen : start = view sc actual) :
    ∃ out, Path base actual trace out ∧ stop = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | cons tag block later ih =>
    obtain ⟨mid, expanded, same, first⟩ := restore_block block actual seen
    obtain ⟨out, rest, equal, second⟩ := ih mid same
    exact ⟨out, .cons tag expanded rest, equal, fun p outside => (second p outside).trans (first p outside)⟩

end Crypto.Kzg.ShiftVals.RISCV64
