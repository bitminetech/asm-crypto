import Proofs.HMACSHA256.RISCV64EntryScope

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Classical

set_option maxRecDepth 16384

/-- Disable instruction fetch outside the HMAC image in an auxiliary memory
view, preserving all byte values and all effective data grants. -/
private noncomputable def fetchView (base : Addr) (m : Memory) : Memory :=
  ⟨fun p => (m.cells p).map fun (perm, byte) =>
    (perm.map (fun f => if linkedCode base p then f else { f with x := false, w := f.w && !f.x }), byte)⟩

private theorem fetch_view_read8 (base : Addr) (m : Memory) (p : Addr) :
    (fetchView base m).read8 p = m.read8 p := by
  cases h : m.cells p <;> simp [fetchView, Arm64.Memory.read8, h]

private theorem fetch_view_read64 (base : Addr) (m : Memory) (p : Addr) :
    (fetchView base m).read64 p = m.read64 p := by
  simp only [Arm64.Memory.read64, fetch_view_read8]

private theorem fetch_view_read_permission (base : Addr) (m : Memory) (p : Addr) :
    ((fetchView base m).perm p).r = (m.perm p).r := by
  cases h : m.cells p with
  | none => simp [fetchView, Arm64.Memory.perm, h]
  | some pair =>
    rcases pair with ⟨perm, byte⟩
    cases perm <;> by_cases held : linkedCode base p <;>
      simp [fetchView, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]

private theorem fetch_view_write_permission (base : Addr) (m : Memory) (p : Addr) :
    (((fetchView base m).perm p).w && !((fetchView base m).perm p).x) =
      ((m.perm p).w && !(m.perm p).x) := by
  cases h : m.cells p with
  | none => simp [fetchView, Arm64.Memory.perm, h]
  | some pair =>
    rcases pair with ⟨perm, byte⟩
    cases perm <;> by_cases held : linkedCode base p <;>
      simp [fetchView, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]

private theorem fetch_view_exec_permission (base : Addr) (m : Memory) (p : Addr) :
    ((fetchView base m).perm p).x = ((m.perm p).x && decide (linkedCode base p)) := by
  cases h : m.cells p with
  | none => simp [fetchView, Arm64.Memory.perm, h]
  | some pair =>
    rcases pair with ⟨perm, byte⟩
    cases perm <;> by_cases held : linkedCode base p <;>
      simp [fetchView, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]

private theorem fetch_view_lazy (base : Addr) (m : Memory) (p : Addr) :
    (fetchView base m).isLazyFree p = m.isLazyFree p := by
  cases h : m.cells p with
  | none => simp [fetchView, Arm64.Memory.isLazyFree, h]
  | some pair =>
    rcases pair with ⟨perm, byte⟩
    cases perm <;> by_cases held : linkedCode base p <;>
      simp [fetchView, Arm64.Memory.isLazyFree, h, held]

private theorem fetch_view_canRead (base : Addr) (m : Memory) (p : Addr) (n : Nat) :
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

private theorem fetch_view_canWrite (base : Addr) (m : Memory) (p : Addr) (n : Nat) :
    (fetchView base m).canWrite p n = m.canWrite p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, fetch_view_write_permission]
    rw [← Arm64.Memory.canWrite, ← Arm64.Memory.canWrite, ih]

private theorem fetch_view_canExec (base : Addr) (m : Memory) (p : Addr) (n : Nat)
    (within : ∀ j < n, linkedCode base (p + BitVec.ofNat 64 j)) :
    (fetchView base m).canExec p n = m.canExec p n := by
  apply Bool.eq_iff_iff.mpr
  simp only [Arm64.Memory.canExec, allPerm_true_iff, fetch_view_exec_permission, Bool.and_eq_true]
  exact ⟨fun h j hj => (h j hj).1, fun h j hj => ⟨h j hj, decide_eq_true (within j hj)⟩⟩

private theorem fetch_view_encoding {base p : Addr} {m : Memory} {input : ByteList}
    (g : EncodedByteList m p input) : EncodedByteList (fetchView base m) p input :=
  ⟨(fetch_view_read64 _ _ _).trans g.size, (fetch_view_read64 _ _ _).trans g.offset,
    (fetch_view_read64 _ _ _).trans g.count, fun i => (fetch_view_read8 _ _ _).trans (g.bytes i)⟩

private theorem fetch_view_routine {base : Addr} {m : Memory} {r : Routine}
    (g : RoutineGrant base r m) (body : r = entry ∨ r = key ∨ r = finish) (size : r.image.size < 2 ^ 64) :
    RoutineGrant base r (fetchView base m) := by
  refine ⟨fun j hj => (fetch_view_read8 _ _ _).trans (g.loaded j hj), g.aligned, ?_⟩
  rw [fetch_view_canExec]
  · exact g.executable
  · intro j hj
    refine .inr ⟨r, body, ?_⟩
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hj.trans size)]
    exact hj

private theorem fetch_view_call {base : Addr} {s : CPU} {keyValue message : ByteList}
    {kn mn capacity : Nat} (g : EntryCall base s keyValue message kn mn capacity) :
    EntryCall base (s.write (fetchView base s.mem)) keyValue message kn mn capacity := by
  let c := g.shaCode
  refine { g with
    resources := { g.resources with
      keyRead := fun p h => (fetch_view_canRead _ _ _ _).trans (g.resources.keyRead p h)
      messageRead := fun p h => (fetch_view_canRead _ _ _ _).trans (g.resources.messageRead p h)
      scratchRead := fun p h => (fetch_view_canRead _ _ _ _).trans (g.resources.scratchRead p h)
      scratchWrite := fun p h => (fetch_view_canWrite _ _ _ _).trans (g.resources.scratchWrite p h)
      macWrite := fun p h => (fetch_view_canWrite _ _ _ _).trans (g.resources.macWrite p h)
      stackRead := fun p h => (fetch_view_canRead _ _ _ _).trans (g.resources.stackRead p h)
      stackWrite := fun p h => (fetch_view_canWrite _ _ _ _).trans (g.resources.stackWrite p h) }
    keyEncoded := fetch_view_encoding g.keyEncoded
    messageEncoded := fetch_view_encoding g.messageEncoded
    capacityAt := (fetch_view_read64 _ _ _).trans g.capacityAt
    entryCode := fetch_view_routine g.entryCode (.inl rfl) (by decide +kernel)
    keyCode := fetch_view_routine g.keyCode (.inr (.inl rfl)) (by decide +kernel)
    finishCode := fetch_view_routine g.finishCode (.inr (.inr rfl)) (by decide +kernel)
    shaCode := {
      loaded := fun i hi => (fetch_view_read8 _ _ _).trans (c.loaded i hi)
      aligned := c.aligned
      valid := c.valid
      readable := (fetch_view_canRead _ _ _ _).trans c.readable
      executable := (fetch_view_canExec _ _ _ _ fun j hj => .inl
        (caller_region_contains_offset _ c.valid j (hj.trans_le (show codeEnd ≤ image.size by decide +kernel)))).trans c.executable
      readonly := fun i hi => (fetch_view_write_permission _ _ _).trans (c.readonly i hi) } }

private theorem ProgramExecution.fetches_within {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : ProgramExecution base s events out)
    (only : ∀ p, (s.mem.perm p).x = true → linkedCode base p) :
    ∀ event ∈ events, ∀ p n, .fetch p n ∈ event → ∀ j < n, linkedCode base (p + BitVec.ofNat 64 j) := by
  induction run with
  | nil => simp
  | cons head _ ih =>
    intro event present p n here j hj
    rcases List.mem_cons.mp present with rfl | later
    · have access := List.all_eq_true.mp head.allowed (.fetch p n) here
      simp only [Access.permitted, Bool.and_eq_true] at access
      exact only _ ((allPerm_true_iff _ (·.x) _ _).mp access.2 j hj)
    · exact ih (fun p h => only p ((congrArg (·.x) (head.perm p)).symm.trans h)) event later p n here j hj

theorem entry_linked_fetches {base : Addr} {s : CPU} {input message : ByteList}
    {kn mn capacity : Nat} {events : List (List Access)}
    (call : EntryCall base s input message kn mn capacity)
    (shape : EntryTrace base s input message capacity events) :
    ∀ event ∈ events, ∀ p n, .fetch p n ∈ event → ∀ j < n, linkedCode base (p + BitVec.ofNat 64 j) := by
  let viewed := s.write (fetchView base s.mem)
  obtain ⟨_, observed, execution, _, _, copied⟩ := entry_execution_from_caller (fetch_view_call call)
  have same : EntryPublic s viewed input input message message :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [entry_same_trace shape copied same]
  apply execution.fetches_within
  intro p h
  change ((fetchView base s.mem).perm p).x = true at h
  rw [fetch_view_exec_permission, Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

end Crypto.HMACSHA256.RISCV64
