import Proofs.HMACSHA256.RISCV64Public
import Proofs.BlsFp6Mul.RISCVMemoryView

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem view restricted_scope restricted_read restricted_write
  restricted_exec restricted_read8 restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)

set_option maxRecDepth 16384

private theorem restricted_read_byte {scope : BorrowScope} {m : Memory} {p : Addr}
    (held : scope.protected p) : (restrictMem scope m).canRead p 1 = m.canRead p 1 :=
  restricted_read (fun i hi => by
    have zero : i = 0 := by omega
    simpa [zero] using held)

private theorem restricted_write_byte {scope : BorrowScope} {m : Memory} {p : Addr}
    (held : scope.exclusive p) : (restrictMem scope m).canWrite p 1 = m.canWrite p 1 :=
  restricted_write (fun i hi => by
    have zero : i = 0 := by omega
    simpa [zero] using held)

private theorem routine_borrowed {base : Addr} {s : CPU} {kn mn capacity : Nat} {r : Routine}
    (one : r = entry ∨ r = key ∨ r = finish) (i : Nat) (inside : i < r.image.size)
    (size : r.image.size < 2 ^ 64) :
    (entryBorrow base s kn mn capacity).protected (routineAddress base r + BitVec.ofNat 64 i) := by
  apply Or.inl ∘ Or.inl ∘ Or.inr
  refine ⟨r, one, ?_⟩
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside.trans size)]
  exact inside

private theorem restricted_entry_grant {base : Addr} {s : CPU} {kn mn capacity : Nat} {r : Routine}
    (one : r = entry ∨ r = key ∨ r = finish) (size : r.image.size < 2 ^ 64)
    (code : RoutineGrant base r s.mem) :
    RoutineGrant base r (restrictMem (entryBorrow base s kn mn capacity) s.mem) :=
  ⟨fun i hi => (restricted_read8 _ _ _).trans (code.loaded i hi), code.aligned,
    (restricted_exec (fun i hi => routine_borrowed one i hi size)).trans code.executable⟩

private theorem restricted_encoding {scope : BorrowScope} {m : Memory} {base : Addr}
    {value : ByteList} (before : EncodedByteList m base value) :
    EncodedByteList (restrictMem scope m) base value := by
  exact ⟨(restricted_read64 _ _ _).trans before.size, (restricted_read64 _ _ _).trans before.offset,
    (restricted_read64 _ _ _).trans before.count, fun i => (restricted_read8 _ _ _).trans (before.bytes i)⟩

private theorem restricted_entry_call {base : Addr} {s : CPU} {input message : ByteList}
    {kn mn capacity : Nat} (call : EntryCall base s input message kn mn capacity) :
    EntryCall base (view (entryBorrow base s kn mn capacity) s) input message kn mn capacity := by
  let scope := entryBorrow base s kn mn capacity
  let g := call.resources
  let c := call.shaCode
  have sha (i : Nat) (inside : i < image.size) :
      scope.protected (shaAddress base + BitVec.ofNat 64 i) :=
    .inl (.inl (.inl (caller_region_contains_offset (callerImage (shaAddress base)) c.valid i inside)))
  refine { call with
    resources := { g with
      keyRead := fun p h => (restricted_read_byte (scope := scope) (.inl (.inr (.inl h)))).trans (g.keyRead p h)
      messageRead := fun p h => (restricted_read_byte (scope := scope) (.inl (.inr (.inr h)))).trans (g.messageRead p h)
      scratchRead := fun p h => (restricted_read_byte (scope := scope) (.inr (.inr (.inl h)))).trans (g.scratchRead p h)
      scratchWrite := fun p h => (restricted_write_byte (scope := scope) (.inr (.inl h))).trans (g.scratchWrite p h)
      macWrite := fun p h => (restricted_write_byte (scope := scope) (.inr (.inr h))).trans (g.macWrite p h)
      stackRead := fun p h => (restricted_read_byte (scope := scope) (.inr (.inl h))).trans (g.stackRead p h)
      stackWrite := fun p h => (restricted_write_byte (scope := scope) (.inl h)).trans (g.stackWrite p h) }
    keyEncoded := restricted_encoding call.keyEncoded
    messageEncoded := restricted_encoding call.messageEncoded
    capacityAt := (restricted_read64 _ _ _).trans call.capacityAt
    entryCode := restricted_entry_grant (.inl rfl) (by decide +kernel) call.entryCode
    keyCode := restricted_entry_grant (.inr (.inl rfl)) (by decide +kernel) call.keyCode
    finishCode := restricted_entry_grant (.inr (.inr rfl)) (by decide +kernel) call.finishCode
    shaCode := {
      loaded := fun i hi => (restricted_read8 _ _ _).trans (c.loaded i hi)
      aligned := c.aligned
      valid := c.valid
      readable := (restricted_read sha).trans c.readable
      executable := (restricted_exec (fun i hi => sha i (hi.trans_le (by decide +kernel)))).trans c.executable
      readonly := ?_ } }
  intro i hi
  let p := shaAddress base + BitVec.ofNat 64 i
  let m := restrictMem scope s.mem
  change ((m.perm p).w && !(m.perm p).x) = false
  by_contra! bad
  have write : ((m.perm p).w && !(m.perm p).x) = true := Bool.eq_true_of_not_eq_false bad
  have exclusive := (restricted_scope scope s.mem).write p write
  have same := restricted_write_byte (scope := scope) (m := s.mem) exclusive
  have granted : m.canWrite p 1 = true := by
    simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, write]
  have denied : s.mem.canWrite p 1 = false := by
    have denied := c.readonly i hi
    change ((s.mem.perm p).w && !(s.mem.perm p).x) = false at denied
    simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, denied]
  rw [same, denied] at granted
  contradiction

/-- The restricted view is used only to infer the footprint. The original
execution and its result still refer to every physical caller cell. -/
theorem entry_trace_owned {base : Addr} {s : CPU} {input message : ByteList}
    {kn mn capacity : Nat} {events : List (List Access)}
    (call : EntryCall base s input message kn mn capacity)
    (shape : EntryTrace base s input message capacity events) :
    ∀ event ∈ events, ∀ access ∈ event,
      CallAccess (entryBorrow base s kn mn capacity) (memoryEvent access) := by
  let scope := entryBorrow base s kn mn capacity
  let cut := view scope s
  obtain ⟨_, observed, execution, _, _, copied⟩ :=
    entry_execution_from_caller (restricted_entry_call call)
  have same : EntryPublic s cut input input message message :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [entry_same_trace shape copied same]
  exact execution.borrowed_accesses scope (restricted_scope scope s.mem)


theorem entry_sha_borrowed {base : Addr} {s : CPU} {n m cap : Nat} {input message : ByteList}
    (c : EntryCall base s input message n m cap) (j : Nat) (inCode : j < codeEnd) :
    (entryBorrow base s n m cap).protected (shaAddress base + BitVec.ofNat 64 j) := by
  apply Or.inl ∘ Or.inl ∘ Or.inl
  apply caller_region_contains_offset _ c.shaCode.valid j
  exact inCode.trans_le (show codeEnd ≤ image.size by decide +kernel)

theorem entry_execution_scheduled {base : Addr} {s : CPU} {input message : ByteList}
    {n m cap : Nat} (c : EntryCall base s input message n m cap)
    (schedule : MemorySchedule (entryBorrow base s n m cap).protected) (tick : Nat) :
    ∃ out events, ScheduledExecution base schedule tick s events out ∧
      events.length ≤ entryStepBound input.bytes.size message.bytes.size cap ∧
      ProtectedEntryResult s out (entryBorrow base s n m cap) cap (hmacSha256 input message cap) ∧
      EntryTrace base s input message cap events ∧
      ∀ event ∈ events, ∀ access ∈ event, CallAccess (entryBorrow base s n m cap) (memoryEvent access) := by
  obtain ⟨serial, events, execution, bound, result, shape⟩ := entry_execution_from_caller c
  have owned := entry_trace_owned c shape
  obtain ⟨out, ran, agree⟩ := execution.scheduled schedule tick
    (show BorrowAgreement (entryBorrow base s n m cap).protected s s from ⟨rfl, rfl, fun _ _ => rfl⟩)
    (fun event shown access present => within_scope (owned event shown access present))
    (entry_sha_borrowed c)
  exact ⟨out, events, ran, bound, entry_result_under_borrow c result agree, shape, owned⟩

end Crypto.HMACSHA256.RISCV64
