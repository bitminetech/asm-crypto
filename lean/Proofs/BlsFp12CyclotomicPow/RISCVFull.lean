import Proofs.BlsFp12CyclotomicPow.RISCVEqual
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option autoImplicit false
namespace Crypto.BlsFp12CyclotomicPow.RISCV64.Ambient
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Memory Access memoryEvent)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_scope restrictMem restricted_read8
  restricted_read restricted_write restricted_exec restore_replay)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

private theorem step_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | core op => exact Crypto.BlsFp6Mul.RISCV64.step_view scope (.core op) s
  | shiftRight => rfl
  | _ => simp only [Op.step,Crypto.BlsFp6Mul.RISCV64.view_register]; split <;> rfl

private theorem accesses_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.accesses (view scope s) = op.accesses s := by
  cases op with
  | core op => exact Crypto.BlsFp6Mul.RISCV64.accesses_view scope (.core op) s
  | _ => rfl

private theorem op_frame (scope : BorrowScope) (s : CPU) (op : Op)
    (rights : ∀ a ∈ op.accesses s, CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op => exact Crypto.BlsFp6Mul.RISCV64.op_frame scope s (.core op) rights p outside
  | shiftRight => rfl
  | _ => simp only [Op.step]; split <;> rfl

private theorem fetch_view (scope : BorrowScope) (base : Addr) (s : CPU) :
    fetch base (view scope s) = fetch base s := by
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
  rw [restricted_read8]; rfl

private theorem permitted_lift (scope : BorrowScope) (m : Crypto.RISCV64.Memory) (a : Access)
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

private theorem restore_wrapper {scope : BorrowScope} {base : Addr}
    {small output : CPU} {events : List (List Access)}
    (path : LinkedReplay base small events output) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, LinkedReplay base actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil =>
    exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @step small out op events fetched allowed _ ih =>
    subst small
    rw [accesses_view, view_mem] at allowed
    rw [fetch_view] at fetched
    have broadened : (op.accesses actual).all (Access.permitted actual.mem) = true :=
      List.all_eq_true.mpr (fun a hit => permitted_lift scope actual.mem a (List.all_eq_true.mp allowed a hit))
    obtain ⟨final, replay, same, untouched⟩ := ih (op.step actual) (step_view scope op actual)
    have rights (a : Access) (h : a ∈ op.accesses actual) :=
      permitted_access_borrow (restricted_scope scope actual.mem) a (List.all_eq_true.mp allowed a h)
    rw [accesses_view]
    exact ⟨final, .step fetched broadened replay, same,
      fun p away => (untouched p away).trans (op_frame scope actual op rights p away)⟩


private theorem square_restore {scope : BorrowScope} {child s t raw : CPU} {events}
    (path : BlsFp12CyclotomicSquareStandard.RISCV64.FullPath child s events t) (small : s = view scope raw) :
    ∃ out, BlsFp12CyclotomicSquareStandard.RISCV64.FullPath child raw events out ∧ t = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = raw.mem.cells p := by
  induction path generalizing raw with
  | nil => exact ⟨_,.nil _,small,fun _ _ => rfl⟩
  | @segment i _ _ _ run =>
    obtain ⟨out,replay,seen,keep⟩ := restore_replay run raw small
    exact ⟨_,.segment (i := i) replay,seen,keep⟩
  | append _ _ first last =>
    obtain ⟨_,front,agree,ka⟩ := first small
    obtain ⟨_,back,seen,kb⟩ := last agree
    exact ⟨_,.append front back,seen,fun p h => (kb p h).trans (ka p h)⟩

private theorem square_map {scope : BorrowScope} {child raw : CPU}
    (place : ImagePlacement BlsFp12CyclotomicSquareStandard.RISCV64.Image.bytes (BlsFp12CyclotomicSquareStandard.RISCV64.Image.address child) scope)
    (code : BlsFp12CyclotomicSquareStandard.RISCV64.Mapped child (view scope raw)) : BlsFp12CyclotomicSquareStandard.RISCV64.Mapped child raw := by
  refine ⟨?_,fun i => (restricted_exec (m := raw.mem) (place.held i)).symm.trans (code.exec i),code.aligned⟩
  · intro i j hj
    have h := code.code i j hj
    change UInt8.ofBitVec ((view scope raw).mem.read8 (i.address child + BitVec.ofNat 64 j)) = _ at h
    rw [view_mem,restricted_read8] at h
    exact h

private theorem multiply_restore {scope : BorrowScope} {child s t raw : CPU} {events}
    (path : BlsFp12MulStandard.RISCV64.FullPath child s events t) (small : s = view scope raw) :
    ∃ out, BlsFp12MulStandard.RISCV64.FullPath child raw events out ∧ t = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = raw.mem.cells p := by
  induction path generalizing raw with
  | nil => exact ⟨_,.nil _,small,fun _ _ => rfl⟩
  | @segment i _ _ _ run =>
    obtain ⟨out,replay,seen,keep⟩ := restore_replay run raw small
    exact ⟨_,.segment (i := i) replay,seen,keep⟩
  | append _ _ first last =>
    obtain ⟨_,front,agree,ka⟩ := first small
    obtain ⟨_,back,seen,kb⟩ := last agree
    exact ⟨_,.append front back,seen,fun p h => (kb p h).trans (ka p h)⟩

private theorem multiply_map {scope : BorrowScope} {child raw : CPU}
    (place : ImagePlacement BlsFp12MulStandard.RISCV64.Image.bytes (BlsFp12MulStandard.RISCV64.Image.address child) scope)
    (code : BlsFp12MulStandard.RISCV64.Mapped child (view scope raw)) : BlsFp12MulStandard.RISCV64.Mapped child raw := by
  refine ⟨?_,fun i => (restricted_exec (m := raw.mem) (place.held i)).symm.trans (code.exec i),code.aligned,?_⟩
  · intro i j hj
    have h := code.code i j hj
    change UInt8.ofBitVec ((view scope raw).mem.read8 (i.address child + BitVec.ofNat 64 j)) = _ at h
    rw [view_mem,restricted_read8] at h
    exact h
  · intro r j hj
    simpa only [view_mem,restricted_read8] using code.suffix r j hj

theorem restore {scope : BorrowScope} {origin start s t raw : CPU} {events}
    (place : Placement origin scope) (pc : start.pc = origin.pc) (path : Path start s events t)
    (small : s = view scope raw) :
    ∃ out, Path origin raw events out ∧ t = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = raw.mem.cells p := by
  induction path generalizing raw with
  | nil => exact ⟨_,.nil _,small,fun _ _ => rfl⟩
  | wrapper code exec run _ ih =>
    subst_vars
    obtain ⟨mid,replay,seen,ka⟩ := restore_wrapper run raw rfl
    obtain ⟨out,back,same,kb⟩ := ih seen
    rw [pc] at code exec replay
    have grant := (restricted_exec (m := raw.mem) place.wrapperHeld).symm.trans exec
    refine ⟨_,.wrapper ⟨?_,?_⟩ grant replay back,same,fun p h => (kb p h).trans (ka p h)⟩
    · intro j hj
      have h := code.bytes j hj
      change UInt8.ofBitVec ((view scope raw).mem.read8 (origin.pc + BitVec.ofNat 64 j)) = _ at h
      rw [view_mem,restricted_read8] at h
      exact h
    · intro j hj
      have x := (allPerm_true_iff _ _ _ _).mp grant j (by omega)
      change (raw.mem.perm (origin.pc + BitVec.ofNat 64 j)).x = true at x
      simp [x]
  | square loc code run fixed _ ih =>
    obtain ⟨mid,replay,seen,ka⟩ := square_restore run small
    obtain ⟨out,back,same,kb⟩ := ih seen
    simp only [squareAnchor,pc] at loc
    rw [small] at code fixed
    rw [seen] at fixed
    exact ⟨_,.square loc (square_map (place.squareHeld _ loc) code) replay
      (fun r h => fixed r h) back,same,fun p h => (kb p h).trans (ka p h)⟩
  | multiply loc code run fixed _ ih =>
    obtain ⟨mid,replay,seen,ka⟩ := multiply_restore run small
    obtain ⟨out,back,same,kb⟩ := ih seen
    simp only [multiplyAnchor,pc] at loc
    rw [small] at code fixed
    rw [seen] at fixed
    exact ⟨_,.multiply loc (multiply_map (place.multiplyHeld _ loc) code) replay
      (fun r h => fixed r h) back,same,fun p h => (kb p h).trans (ka p h)⟩
end Crypto.BlsFp12CyclotomicPow.RISCV64.Ambient
