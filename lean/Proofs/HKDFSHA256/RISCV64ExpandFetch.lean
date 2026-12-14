import Proofs.HKDFSHA256.RISCV64ExpandGrants
import Proofs.HKDFSHA256.RISCV64ExpandSymbolicEqual

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Baseline Crypto.Reference
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (key finish routineAddress shaAddress RoutineGrant ProgramExecution ProgramStep ShaCode permitted_access_borrow)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Classical

set_option maxRecDepth 16384
set_option maxHeartbeats 6500000

/-- Disable instruction fetch outside the HMAC image in an auxiliary memory
view, preserving all byte values and all effective data grants. -/
noncomputable def fetchView (base : Addr) (m : Crypto.RISCV64.Memory) : Crypto.RISCV64.Memory :=
  ⟨fun p => (m.cells p).map fun (perm, byte) =>
    (perm.map (fun f => if expandCode base p then f else { f with x := false, w := f.w && !f.x }), byte)⟩

private theorem fetch_view_read8 (base : Addr) (m : Crypto.RISCV64.Memory) (p : Addr) :
    (fetchView base m).read8 p = m.read8 p := by
  cases h : m.cells p <;> simp [fetchView, Arm64.Memory.read8, h]

private theorem fetch_view_read64 (base : Addr) (m : Crypto.RISCV64.Memory) (p : Addr) :
    (fetchView base m).read64 p = m.read64 p := by
  simp only [Arm64.Memory.read64, fetch_view_read8]

private theorem fetch_view_read_permission (base : Addr) (m : Crypto.RISCV64.Memory) (p : Addr) :
    ((fetchView base m).perm p).r = (m.perm p).r := by
  cases h : m.cells p with
  | none => simp [fetchView, Arm64.Memory.perm, h]
  | some pair =>
    rcases pair with ⟨perm, byte⟩
    cases perm <;> by_cases held : expandCode base p <;>
      simp [fetchView, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]

private theorem fetch_view_write_permission (base : Addr) (m : Crypto.RISCV64.Memory) (p : Addr) :
    (((fetchView base m).perm p).w && !((fetchView base m).perm p).x) =
      ((m.perm p).w && !(m.perm p).x) := by
  cases h : m.cells p with
  | none => simp [fetchView, Arm64.Memory.perm, h]
  | some pair =>
    rcases pair with ⟨perm, byte⟩
    cases perm <;> by_cases held : expandCode base p <;>
      simp [fetchView, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]

private theorem fetch_view_exec_permission (base : Addr) (m : Crypto.RISCV64.Memory) (p : Addr) :
    ((fetchView base m).perm p).x = ((m.perm p).x && decide (expandCode base p)) := by
  cases h : m.cells p with
  | none => simp [fetchView, Arm64.Memory.perm, h]
  | some pair =>
    rcases pair with ⟨perm, byte⟩
    cases perm <;> by_cases held : expandCode base p <;>
      simp [fetchView, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]

private theorem fetch_view_lazy (base : Addr) (m : Crypto.RISCV64.Memory) (p : Addr) :
    (fetchView base m).isLazyFree p = m.isLazyFree p := by
  cases h : m.cells p with
  | none => simp [fetchView, Arm64.Memory.isLazyFree, h]
  | some pair =>
    rcases pair with ⟨perm, byte⟩
    cases perm <;> by_cases held : expandCode base p <;>
      simp [fetchView, Arm64.Memory.isLazyFree, h, held]

private theorem fetch_view_canRead (base : Addr) (m : Crypto.RISCV64.Memory) (p : Addr) (n : Nat) :
    (fetchView base m).canRead p n = m.canRead p n := by
  have perms (p : Addr) (n : Nat) : (fetchView base m).allPerm (·.r) p n = m.allPerm (·.r) p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allPerm, fetch_view_read_permission, ih]
  have lazy (p : Addr) (n : Nat) : (fetchView base m).allNoLazyFree p n = m.allNoLazyFree p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allNoLazyFree, fetch_view_lazy, ih]
  simp only [Arm64.Memory.canRead, perms, lazy]

private theorem fetch_view_canWrite (base : Addr) (m : Crypto.RISCV64.Memory) (p : Addr) (n : Nat) :
    (fetchView base m).canWrite p n = m.canWrite p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, fetch_view_write_permission]
    rw [← Arm64.Memory.canWrite, ← Arm64.Memory.canWrite, ih]

private theorem fetch_view_canExec (base : Addr) (m : Crypto.RISCV64.Memory) (p : Addr) (n : Nat)
    (within : ∀ j < n, expandCode base (p + BitVec.ofNat 64 j)) :
    (fetchView base m).canExec p n = m.canExec p n := by
  apply Bool.eq_iff_iff.mpr
  simp only [Arm64.Memory.canExec, allPerm_true_iff, fetch_view_exec_permission, Bool.and_eq_true]
  exact ⟨fun h j hj => (h j hj).1, fun h j hj => ⟨h j hj, decide_eq_true (within j hj)⟩⟩

private theorem fetch_view_encoding {base p : Addr} {m : Crypto.RISCV64.Memory} {input : ByteList}
    (g : EncodedByteList m p input) : EncodedByteList (fetchView base m) p input :=
  ⟨(fetch_view_read64 _ _ _).trans g.size, (fetch_view_read64 _ _ _).trans g.offset,
    (fetch_view_read64 _ _ _).trans g.count, fun i => (fetch_view_read8 _ _ _).trans (g.bytes i)⟩

private theorem fetch_view_routine {base : Addr} {m : Crypto.RISCV64.Memory} {r : Routine}
    (g : RoutineGrant base r m)
    (text : ∀ j < r.image.size, expandCode base (routineAddress base r + BitVec.ofNat 64 j)) :
    RoutineGrant base r (fetchView base m) := by
  exact ⟨fun j hj => (fetch_view_read8 _ _ _).trans (g.loaded j hj), g.aligned,
    (fetch_view_canExec _ _ _ _ text).trans g.executable⟩

theorem ExpandCall.fetchView {base : Addr} {s : CPU} {b : ExpandBuffers} {prk info : ByteList}
    {length : Nat} (g : ExpandCall base s b prk info length)
    (expandRAM : RAMWindow (routineAddress base expand) expand.image.size)
    (keyRAM : RAMWindow (routineAddress base key) key.image.size)
    (finishRAM : RAMWindow (routineAddress base finish) finish.image.size) :
    ExpandCall base (s.write (fetchView base s.mem)) b prk info length := by
  have shaInScope (i : Nat) (hi : i < image.size) :
      expandCode base (shaAddress base + BitVec.ofNat 64 i) :=
    .inr (.inr (.inr (caller_region_contains_offset _ g.shaCode.valid i hi)))
  exact {
    g with
    data := { g.data with
      prkBytes := fetch_view_encoding g.data.prkBytes
      infoBytes := fetch_view_encoding g.data.infoBytes
      lengthBytes := (fetch_view_read64 _ _ _).trans g.data.lengthBytes
      scratchBytes := (fetch_view_read64 _ _ _).trans g.data.scratchBytes
      outputBytes := (fetch_view_read64 _ _ _).trans g.data.outputBytes }
    code := fetch_view_routine g.code
      (fun i hi => .inl (caller_region_contains_offset (⟨routineAddress base expand, expand.image.size⟩ : Region) expandRAM.noWrap i hi))
    keyCode := fetch_view_routine g.keyCode
      (fun i hi => .inr (.inl (caller_region_contains_offset (⟨routineAddress base key, key.image.size⟩ : Region) keyRAM.noWrap i hi)))
    finishCode := fetch_view_routine g.finishCode
      (fun i hi => .inr (.inr (.inl (caller_region_contains_offset (⟨routineAddress base finish, finish.image.size⟩ : Region) finishRAM.noWrap i hi))))
    shaCode := {
      loaded := fun i hi => (fetch_view_read8 _ _ _).trans (g.shaCode.loaded i hi)
      aligned := g.shaCode.aligned
      valid := g.shaCode.valid
      readable := (fetch_view_canRead _ _ _ _).trans g.shaCode.readable
      executable := (fetch_view_canExec _ _ _ _ (fun i hi => shaInScope i
        (hi.trans_le (show codeEnd ≤ image.size by decide +kernel)))).trans g.shaCode.executable
      readonly := fun i hi => (fetch_view_write_permission _ _ _).trans (g.shaCode.readonly i hi) }
    prkRead := (fetch_view_canRead _ _ _ _).trans g.prkRead
    infoRead := (fetch_view_canRead _ _ _ _).trans g.infoRead
    lengthRead := (fetch_view_canRead _ _ _ _).trans g.lengthRead
    scratchRead := (fetch_view_canRead _ _ _ _).trans g.scratchRead
    scratchWrite := (fetch_view_canWrite _ _ _ _).trans g.scratchWrite
    outputHeaderRead := (fetch_view_canRead _ _ _ _).trans g.outputHeaderRead
    outputWrite := (fetch_view_canWrite _ _ _ _).trans g.outputWrite
    stackRead := fun p h => (fetch_view_canRead _ _ _ _).trans (g.stackRead p h)
    stackWrite := fun p h => (fetch_view_canWrite _ _ _ _).trans (g.stackWrite p h) }

theorem fetches_within_expand {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : ProgramExecution base s events out)
    (only : ∀ p, (s.mem.perm p).x = true → expandCode base p) :
    ∀ event ∈ events, ∀ p n, .fetch p n ∈ event → ∀ j < n, expandCode base (p + BitVec.ofNat 64 j) := by
  induction run with
  | nil => simp
  | cons head _ ih =>
    intro event present p n here j hj
    rcases List.mem_cons.mp present with rfl | later
    · have access := List.all_eq_true.mp head.allowed (.fetch p n) here
      simp only [Access.permitted, Bool.and_eq_true] at access
      exact only _ ((allPerm_true_iff _ (·.x) _ _).mp access.2 j hj)
    · exact ih (fun p h => only p ((congrArg (·.x) (head.perm p)).symm.trans h)) event later p n here j hj

theorem filtered_fetches {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : ProgramExecution base (s.write (fetchView base s.mem)) events out) :
    ∀ event ∈ events, ∀ p n, .fetch p n ∈ event → ∀ j < n, expandCode base (p + BitVec.ofNat 64 j) := by
  apply fetches_within_expand run
  intro p hit
  change ((fetchView base s.mem).perm p).x = true at hit
  rw [fetch_view_exec_permission, Bool.and_eq_true] at hit
  exact of_decide_eq_true hit.2

private theorem fetch_view_write8 (base : Addr) (m : Crypto.RISCV64.Memory)
    (p : Addr) (byte : BitVec 8) :
    fetchView base (m.write8 p byte) = (fetchView base m).write8 p byte := by
  ext q
  by_cases eq : q = p
  · subst q
    cases cell : m.cells p with
    | none => simp [fetchView, Arm64.Memory.write8, Arm64.Memory.rawPerm, cell]
    | some pair =>
      rcases pair with ⟨perm, old⟩
      cases perm <;> by_cases text : expandCode base p <;>
        simp [fetchView, Arm64.Memory.write8, Arm64.Memory.rawPerm, cell, text]
  · simp [fetchView, Arm64.Memory.write8, eq]

private theorem fetch_view_permitted (base : Addr) (m : Crypto.RISCV64.Memory) (a : Access)
    (permitted : a.permitted (fetchView base m) = true) : a.permitted m = true := by
  cases a with
  | read p w => simpa only [Access.permitted, fetch_view_canRead] using permitted
  | write p w => simpa only [Access.permitted, fetch_view_canWrite] using permitted
  | fetch p n =>
    simp only [Access.permitted, Bool.and_eq_true] at permitted ⊢
    refine ⟨permitted.1, (allPerm_true_iff _ _ _ _).mpr fun i hi => ?_⟩
    have chosen := (allPerm_true_iff _ (·.x) _ _).mp permitted.2 i hi
    rw [fetch_view_exec_permission, Bool.and_eq_true] at chosen
    exact chosen.1

noncomputable def expandReplayView (base : Addr) (scope : BorrowScope) : ReplayMemoryView scope where
  map m := fetchView base ((clippedReplayView scope).map m)
  read8 m p := (fetch_view_read8 _ _ _).trans ((clippedReplayView scope).read8 m p)
  write8 m p byte := by rw [(clippedReplayView scope).write8, fetch_view_write8]
  permit m a h := (clippedReplayView scope).permit m a (fetch_view_permitted base _ a h)
  borrowed m a h := (clippedReplayView scope).borrowed m a (fetch_view_permitted base _ a h)

private theorem fetch_view_nonexec (base : Addr) (m : Crypto.RISCV64.Memory) (p : Addr)
    (nx : (m.perm p).x = false) : (fetchView base m).cells p = m.cells p := by
  cases cell : m.cells p with
  | none => simp [fetchView, cell]
  | some pair =>
    rcases pair with ⟨perm, byte⟩
    cases perm with
    | none => simp [fetchView, cell]
    | some flags =>
      rcases flags with ⟨r, w, x, lazy, anon⟩
      by_cases text : expandCode base p <;> cases x <;> simp_all [fetchView, Arm64.Memory.perm, Arm64.Perm.rwx]

private theorem region_nx (m : Crypto.RISCV64.Memory) (r : Region) (p : Addr)
    (held : r.Contains p) (write : m.canWrite r.base r.bytes = true) : (m.perm p).x = false := by
  let delta := p.toNat - r.base.toNat
  have inside : delta < r.bytes := by
    have low := held.1
    have high := held.2
    omega
  have atP : r.base + BitVec.ofNat 64 delta = p := by
    dsimp only [delta]
    rw [← BitVec.toNat_sub_of_le held.1]
    exact Crypto.ARM64.Imported.address_reconstruct r.base p
  have writeByte := (allPerm_true_iff _ _ _ _).mp write delta inside
  rw [atP] at writeByte
  cases h : (m.perm p).x <;> simp_all

theorem ExpandCall.exclusive_nx {base : Addr} {s : CPU} {b : ExpandBuffers} {prk info : ByteList}
    {length : Nat} (g : ExpandCall base s b prk info length) (p : Addr)
    (held : (b.scope (expandCode base)).exclusive p) : (s.mem.perm p).x = false := by
  rcases held with scratch | output | stack
  · exact region_nx s.mem b.scratch p scratch g.scratchWrite
  · exact region_nx s.mem b.output p output g.outputWrite
  · have write := g.stackWrite p stack
    exact region_nx s.mem ⟨p, 1⟩ p (by simp [Region.Contains]) write

theorem expandReplayView_exclusive {base : Addr} {scope : BorrowScope} {m : Crypto.RISCV64.Memory}
    {p : Addr} (held : scope.exclusive p) (nx : (m.perm p).x = false) :
    ((expandReplayView base scope).map m).cells p = m.cells p := by
  have keep := exclusive_cell (m := m) held
  change (fetchView base (restrictMem scope m)).cells p = m.cells p
  rw [fetch_view_nonexec]
  · exact keep
  · simpa only [Arm64.Memory.perm, Arm64.Memory.rawPerm, keep] using nx

end Crypto.HKDFSHA256.RISCV64
