import Proofs.BlsG1Uncompress.RISCVExtendedFrame
import Proofs.BlsFp6Mul.RISCVPolyViewReplay

set_option maxRecDepth 20000
namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Memory Access memoryEvent)
open Crypto.BlsFp6Mul.RISCV64 (view view_pc view_mem restrictMem restricted_exec restricted_read restricted_write
  restricted_scope restricted_read8 accesses_view step_view op_frame restore_replay poly_restore_replay)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)
open Crypto.Keccak256 (fetchBytes byteLength)
open Crypto.RISCV64.SailPort (ChunkCodePlacement OperandMemory)

private theorem access_lift (scope : BorrowScope) (m : Memory) (a : Access)
    (h : a.permitted (restrictMem scope m) = true) : a.permitted m = true := by
  have own := permitted_access_borrow (restricted_scope scope m) a h
  cases a with
  | fetch p n =>
    have held (i : Nat) (hi : i < n) : scope.protected (p + BitVec.ofNat 64 i) := own.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_exec (m := m) held] using h
  | read p w =>
    have held (i : Nat) (hi : i < w.bytes) : scope.protected (p + BitVec.ofNat 64 i) := own.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_read (m := m) held] using h
  | write p w =>
    have held (i : Nat) (hi : i < w.bytes) : scope.exclusive (p + BitVec.ofNat 64 i) := own.2.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_write (m := m) held] using h

private theorem grants_lift (scope : BorrowScope) (m : Memory) (events : List Access)
    (granted : events.all (Access.permitted (restrictMem scope m)) = true) :
    events.all (Access.permitted m) = true :=
  List.all_eq_true.mpr (fun a hit => access_lift scope m a (List.all_eq_true.mp granted a hit))

private theorem wrapper_fetch_view (scope : BorrowScope) (base : Addr) (s : CPU) :
    fetch base (view scope s) = fetch base s := by
  change (decodeAt (s.pc - base).toNat).bind (fun op =>
      Crypto.AES128CTR.RISCV64.decodeChunk (fetchBytes (fun p => UInt8.ofBitVec ((restrictMem scope s.mem).read8 p)) s.pc op.width)) =
    (decodeAt (s.pc - base).toNat).bind (fun op =>
      Crypto.AES128CTR.RISCV64.decodeChunk (fetchBytes (fun p => UInt8.ofBitVec (s.mem.read8 p)) s.pc op.width))
  simp only [restricted_read8]

private theorem poly_fetch_view (scope : BorrowScope) (bytes : List (Array UInt8)) (base : Addr) (s : CPU) :
    Crypto.Poly1305.RISCV64.fetch bytes base (view scope s) =
      Crypto.Poly1305.RISCV64.fetch bytes base s := by
  unfold Crypto.Poly1305.RISCV64.fetch
  simp only [view_pc, view_mem, restricted_read8]

theorem LinkedReplay.restore {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {small output : CPU} {events : List (List Access)} (path : LinkedReplay base children small events output)
    (scope : BorrowScope) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, LinkedReplay base children actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @wrapper small out op events fetched allowed tail ih =>
    subst small
    have rights := allowed
    rw [accesses_view, view_mem] at rights
    rw [wrapper_fetch_view] at fetched
    obtain ⟨final, replay, related, untouched⟩ := ih (op.step actual) (step_view scope op actual)
    refine ⟨final, (accesses_view scope op actual).symm ▸
      .wrapper fetched (grants_lift scope actual.mem _ rights) replay, related, ?_⟩
    intro p outside
    exact (untouched p outside).trans (op_frame scope actual op
      (fun a hit => permitted_access_borrow (restricted_scope scope actual.mem) a
        (List.all_eq_true.mp rights a hit)) p outside)
  | @child small out op events bytes addr member fetched allowed tail ih =>
    subst small
    have accessEq : op.accesses (view scope actual) = op.accesses actual := accesses_view scope (.core op) actual
    have rights := allowed
    rw [accessEq, view_mem] at rights
    rw [poly_fetch_view] at fetched
    obtain ⟨final, replay, related, untouched⟩ := ih (op.step actual) (step_view scope (.core op) actual)
    refine ⟨final, accessEq.symm ▸ .child member fetched (grants_lift scope actual.mem _ rights) replay, related, ?_⟩
    intro p outside
    exact (untouched p outside).trans (op_frame scope actual (.core op)
      (fun a hit => permitted_access_borrow (restricted_scope scope actual.mem) a
        (List.all_eq_true.mp rights a hit)) p outside)

theorem StandardMixedReplay.restore {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {small output : CPU} {events : List (List Access)}
    (path : StandardMixedReplay base polyChildren scalarChildren small events output)
    (scope : BorrowScope) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, StandardMixedReplay base polyChildren scalarChildren actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | poly front tail ih =>
    obtain ⟨next, front, related, frontFrame⟩ := front.restore scope actual seen
    obtain ⟨final, tail, last, tailFrame⟩ := ih next related
    exact ⟨final, .poly front tail, last, fun p outside => (tailFrame p outside).trans (frontFrame p outside)⟩
  | scalar member front tail ih =>
    obtain ⟨next, front, related, frontFrame⟩ := restore_replay front actual seen
    obtain ⟨final, tail, last, tailFrame⟩ := ih next related
    exact ⟨final, .scalar member front tail, last, fun p outside => (tailFrame p outside).trans (frontFrame p outside)⟩

private theorem loaded_lift (scope : BorrowScope) (s : CPU) {bytes : List (Array UInt8)} {base : Addr}
    (loaded : Crypto.Poly1305.RISCV64.loaded bytes base (view scope s)) :
    Crypto.Poly1305.RISCV64.loaded bytes base s := by
  intro i within
  simpa only [view_mem, restricted_read8] using loaded i within

private theorem placement_lift (scope : BorrowScope) (s : CPU) {bytes : List (Array UInt8)} {base : Addr}
    (place : ChunkCodePlacement bytes base (view scope s).mem) :
    ChunkCodePlacement bytes base s.mem := by
  have all := (Crypto.ARM64.Imported.allPerm_true_iff (restrictMem scope s.mem) (·.x) base
    (byteLength bytes + 2)).mp place.executable
  have held (i : Nat) (hi : i < byteLength bytes + 2) :
      scope.protected (base + BitVec.ofNat 64 i) :=
    (restricted_scope scope s.mem).exec _ (all i hi)
  exact ⟨place.window, (restricted_exec (m := s.mem) held).symm ▸ place.executable, place.packed⟩

private theorem pow_step_view (scope : BorrowScope) (op : Crypto.BlsFpPow.RISCV64.Op) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | core op => exact step_view scope (.core op) s
  | shiftNibble => rfl
  | branchSigned =>
    simp only [Crypto.BlsFpPow.RISCV64.Op.step, Crypto.BlsFp6Mul.RISCV64.view_register]
    split <;> rfl

private theorem pow_accesses_view (scope : BorrowScope) (op : Crypto.BlsFpPow.RISCV64.Op) (s : CPU) :
    op.accesses (view scope s) = op.accesses s := by
  cases op with
  | core op => exact accesses_view scope (.core op) s
  | shiftNibble | branchSigned => rfl

private theorem pow_frame (scope : BorrowScope) (s : CPU) (op : Crypto.BlsFpPow.RISCV64.Op)
    (rights : ∀ a ∈ op.accesses s, CallAccess scope (memoryEvent a))
    (p : Addr) (away : ¬scope.exclusive p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op => exact op_frame scope s (.core op) rights p away
  | shiftNibble => rfl
  | branchSigned =>
    simp only [Crypto.BlsFpPow.RISCV64.Op.step]
    split <;> rfl

private theorem restore_power_serial {base : Addr} {small output : CPU} {events : List (List Access)}
    (path : Crypto.BlsFpPow.RISCV64.Standard.Serial base small events output)
    (scope : BorrowScope) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Crypto.BlsFpPow.RISCV64.Standard.Serial base actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @step small out op off events decoded pc loaded placed operands rest ih =>
    subst small
    have acc := pow_accesses_view scope op actual
    have rights := operands.permitted
    rw [acc, view_mem] at rights
    obtain ⟨final, replay, related, untouched⟩ := ih (op.step actual) (pow_step_view scope op actual)
    have live : OperandMemory actual (op.accesses actual) :=
      ⟨grants_lift scope actual.mem _ rights, by simpa only [acc] using operands.placed⟩
    have lifted : Crypto.BlsFpPow.RISCV64.Standard.Serial base actual (op.accesses actual :: events) final :=
      .step decoded pc (loaded_lift scope actual loaded) (placement_lift scope actual placed) live replay
    refine ⟨final, acc.symm ▸ lifted, related, ?_⟩
    intro p away
    exact (untouched p away).trans
      (pow_frame scope actual op (fun a hit => permitted_access_borrow (restricted_scope scope actual.mem) a
        (List.all_eq_true.mp rights a hit)) p away)

private theorem restore_power {base : Addr} {small output : CPU} {events : List (List Access)}
    (path : Crypto.BlsFpPow.RISCV64.Standard.Native base small events output)
    (scope : BorrowScope) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Crypto.BlsFpPow.RISCV64.Standard.Native base actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | done => exact ⟨actual, .done _, seen, fun _ _ => rfl⟩
  | wrapper front tail ih =>
    obtain ⟨next, front, related, frontFrame⟩ := restore_power_serial front scope actual seen
    obtain ⟨final, tail, last, tailFrame⟩ := ih next related
    exact ⟨final, .wrapper front tail, last, fun p outside => (tailFrame p outside).trans (frontFrame p outside)⟩
  | product loaded placed front tail ih =>
    subst_vars
    obtain ⟨next, front, related, frontFrame⟩ := poly_restore_replay front actual rfl
    obtain ⟨final, tail, last, tailFrame⟩ := ih next related
    exact ⟨final, .product (loaded_lift scope actual loaded) (placement_lift scope actual placed) front tail,
      last, fun p outside => (tailFrame p outside).trans (frontFrame p outside)⟩

private theorem restore_sqrt {base : Addr} {small output : CPU} {events : List (List Access)}
    (path : Crypto.BlsFpSqrt.RISCV64.Standard.Native base small events output)
    (scope : BorrowScope) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Crypto.BlsFpSqrt.RISCV64.Standard.Native base actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | done => exact ⟨actual, .done _, seen, fun _ _ => rfl⟩
  | block image loaded placed front tail ih =>
    subst_vars
    obtain ⟨next, front, related, frontFrame⟩ := poly_restore_replay front actual rfl
    obtain ⟨final, tail, last, tailFrame⟩ := ih next related
    exact ⟨final, .block image (loaded_lift scope actual loaded) (placement_lift scope actual placed) front tail,
      last, fun p outside => (tailFrame p outside).trans (frontFrame p outside)⟩
  | power front tail ih =>
    obtain ⟨next, front, related, frontFrame⟩ := restore_power front scope actual seen
    obtain ⟨final, tail, last, tailFrame⟩ := ih next related
    exact ⟨final, .power front tail, last, fun p outside => (tailFrame p outside).trans (frontFrame p outside)⟩

theorem ExtendedReplay.restore {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {small output : CPU} {events : List (List Access)} (path : ExtendedReplay base polyChildren scalarChildren small events output)
    (scope : BorrowScope) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, ExtendedReplay base polyChildren scalarChildren actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | mixed front tail ih =>
    obtain ⟨next, front, related, frontFrame⟩ := front.restore scope actual seen
    obtain ⟨final, tail, last, tailFrame⟩ := ih next related
    exact ⟨final, .mixed front tail, last, fun p outside => (tailFrame p outside).trans (frontFrame p outside)⟩
  | sqrt front tail ih =>
    obtain ⟨next, front, related, frontFrame⟩ := restore_sqrt front scope actual seen
    obtain ⟨final, tail, last, tailFrame⟩ := ih next related
    exact ⟨final, .sqrt front tail, last, fun p outside => (tailFrame p outside).trans (frontFrame p outside)⟩

private theorem LinkedReplay.borrowed {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {small output : CPU} {events : List (List Access)} (path : LinkedReplay base children small events output)
    {scope : BorrowScope} (rights : ScopedPermissions scope small.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction path with
  | nil => simp
  | @wrapper s t op events fetched allowed rest ih =>
    intro e hit a member
    rcases List.mem_cons.mp hit with same | later
    · subst e
      exact permitted_access_borrow rights a (List.all_eq_true.mp allowed a member)
    · exact ih (rights.preserved (op.permissions s)) e later a member
  | @child s t op events bytes addr member fetched allowed rest ih =>
    intro e hit a observed
    rcases List.mem_cons.mp hit with same | later
    · subst e
      exact permitted_access_borrow rights a (List.all_eq_true.mp allowed a observed)
    · exact ih (rights.preserved (op.permissions s)) e later a observed

private theorem StandardMixedReplay.borrowed {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {small output : CPU} {events : List (List Access)}
    (path : StandardMixedReplay base polyChildren scalarChildren small events output)
    {scope : BorrowScope} (rights : ScopedPermissions scope small.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction path with
  | nil => simp
  | @poly s next out a b front rest ih =>
    intro e hit
    rcases List.mem_append.mp hit with before | after
    · exact front.borrowed rights e before
    · have segment : StandardMixedReplay base polyChildren scalarChildren s a next := by
        simpa only [List.append_nil] using StandardMixedReplay.poly front (.nil next)
      exact ih (rights.preserved segment.perm) e after
  | @scalar s next out a b bytes addr member front rest ih =>
    intro e hit
    rcases List.mem_append.mp hit with before | after
    · exact front.borrowed_accesses rights e before
    · have segment : StandardMixedReplay base polyChildren scalarChildren s a next := by
        simpa only [List.append_nil] using StandardMixedReplay.scalar member front (.nil next)
      exact ih (rights.preserved segment.perm) e after

theorem ExtendedReplay.borrowed {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {small output : CPU} {events : List (List Access)} (path : ExtendedReplay base polyChildren scalarChildren small events output)
    {scope : BorrowScope} (rights : ScopedPermissions scope small.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction path with
  | nil => simp
  | mixed front rest ih =>
    intro e hit
    rcases List.mem_append.mp hit with before | after
    · exact front.borrowed rights e before
    · exact ih (rights.preserved front.perm) e after
  | sqrt front rest ih =>
    intro e hit
    rcases List.mem_append.mp hit with before | after
    · exact front.borrowed rights e before
    · exact ih (rights.preserved front.perm) e after

end Crypto.BlsG1Uncompress.RISCV64
