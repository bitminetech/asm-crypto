import Proofs.BlsFp12Inverse.RISCVInverse

namespace Crypto.BlsFp12Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay SailRun)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)

inductive Native {base : Addr} (c : Invocation base) :
    CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Native c s [] s
  | segment {i : Image} {s t : CPU} {events : List (List Access)}
      (entry : Context c s) (ordinary : ∀ r, i ≠ .inverse r)
      (path : Replay i.bytes (i.address c.cpu) s events t) : Native c s events t
  | inverse {s t : CPU} {off : Nat} {events : List (List Access)}
      (entry : Entered c.cpu s inverseSite off) (ctx : Context c s) (even : off % 2 = 0)
      (canonical : (coefficients (layout c.cpu) s.mem .scratch 0).canonical)
      (path : Crypto.BlsFp6Inverse.RISCV64.Native (inverse_invocation c entry ctx even canonical) s events t) :
    Native c s events t
  | append {s mid t : CPU} {head rest : List (List Access)}
      (first : Native c s head mid) (last : Native c mid rest t) : Native c s (head ++ rest) t

inductive SailPath {authority : BorrowScope} (env : MemorySchedule authority.protected) (base : Addr) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : SailPath env base tick m s [] m s
  | segment {tick : Nat} {start final : Machine} {s t : CPU} {events : List (List Access)}
      (retired : SailRun env tick start s events final t) : SailPath env base tick start s events final t
  | inverse {tick : Nat} {start final : Machine} {s t : CPU} {events : List (List Access)}
      (retired : Crypto.BlsFp6Inverse.RISCV64.SailPath env base tick start s events final t) :
    SailPath env base tick start s events final t
  | append {tick : Nat} {start middle final : Machine} {s mid t : CPU} {head rest : List (List Access)}
      (first : SailPath env base tick start s head middle mid)
      (last : SailPath env base (tick + head.length) middle mid rest final t) :
    SailPath env base tick start s (head ++ rest) final t

theorem image_held {base : Addr} (c : Invocation base) (i : Image) (off : Nat)
    (valid : off < byteLength i.bytes + 2) :
    (scope c.cpu).protected (i.address c.cpu + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨i, caller_region_contains_offset (i.region c.cpu) (c.placement i).window.noWrap off valid⟩)

theorem Native.borrowed {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (path : Native c s events t) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope c.cpu) (memoryEvent a) := by
  induction path with
  | nil => simp
  | segment ctx _ run => exact run.borrowed_accesses (c.permissions.preserved ctx.permissions)
  | inverse _ _ _ _ run => exact run.borrowed
  | append _ _ first last =>
    intro e belongs a included
    exact (List.mem_append.mp belongs).elim
      (fun head => first e head a included) (fun rest => last e rest a included)

private theorem realize_segment {base : Addr} {c : Invocation base} {i : Image} {s t initial : CPU}
    {events : List (List Access)} (path : Replay i.bytes (i.address c.cpu) s events t)
    (ordinary : ∀ r, i ≠ .inverse r) (ctx : Context c s)
    (env : MemorySchedule (scope c.cpu).protected) (tick : Nat)
    (agree : BorrowAgreement (scope c.cpu).protected s initial)
    (ram : ∀ p, (scope c.cpu).protected p → RAMWindow p 1)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine initial) :
    ∃ final out, SailRun env tick machine initial events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope c.cpu).protected t out := by
  have held := image_held c i
  have permissions := c.permissions.preserved ctx.permissions
  have borrowed := path.borrowed_accesses permissions
  obtain ⟨out, scheduled, related⟩ := path.scheduled env tick agree
    (fun e he a ha => within_scope (borrowed e he a ha)) (fun j h => held j (by omega))
  have checked := i.verified ordinary
  have code : ScheduledCode env i.bytes (i.address c.cpu) initial := by
    refine ⟨?_, ⟨(c.placement i).window, ?_, checked.packed⟩, fun off fits => held off (by omega), ?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans (ctx.mapped.code i j fits)
    · have same (j : Nat) (fits : j < byteLength i.bytes + 2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans (ctx.mapped.exec i)
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength i.bytes + 2) := env.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨m, retired, matchesOut, stable⟩ := scheduled.to_sail checked code ram borrowed board state
  exact ⟨m, out, retired, matchesOut, stable, related⟩

set_option maxHeartbeats 4000000 in
theorem Native.scheduled {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (path : Native c s events t) (env : MemorySchedule (scope c.cpu).protected)
    (ram : ∀ p, (scope c.cpu).protected p → RAMWindow p 1)
    (tick : Nat) {machine : Machine} {current : CPU}
    (board : ScalarBoard machine) (state : StateAgrees machine current)
    (agree : BorrowAgreement (scope c.cpu).protected s current) :
    ∃ final out, SailPath env (BlsFp6Inverse.RISCV64.inverseBase (nested c.cpu)) tick machine current events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scope c.cpu).protected t out := by
  induction path generalizing tick machine current with
  | nil => exact ⟨machine, current, .nil _ _ _, state, fun _ _ => rfl, agree⟩
  | segment ctx ordinary run =>
    obtain ⟨m, out, retired, machineView, system, related⟩ :=
      realize_segment run ordinary ctx env tick agree ram board state
    exact ⟨m, out, .segment retired, machineView, system, related⟩
  | @inverse _s _ _ _ entry _ _ _ run =>
    obtain ⟨m, out, retired, machineView, system, related⟩ := run.scheduled env ram tick board state agree
    change BlsFp6Inverse.RISCV64.SailPath env (BlsFp6Inverse.RISCV64.inverseBase _s) tick machine current _ m out at retired
    rw [inverse_constants_eq entry] at retired
    exact ⟨m, out, .inverse retired, machineView, system, related⟩
  | @append s mid t first second _ _ ihFirst ihLast =>
    obtain ⟨m, now, pathA, stateA, systemA, relatedA⟩ := ihFirst tick board state agree
    obtain ⟨finish, out, pathB, stateB, systemB, relatedB⟩ :=
      ihLast (tick + first.length) (board.of_system systemA) stateA relatedA
    exact ⟨finish, out, .append pathA pathB, stateB, systemA.trans systemB, relatedB⟩

end Crypto.BlsFp12Inverse.RISCV64
