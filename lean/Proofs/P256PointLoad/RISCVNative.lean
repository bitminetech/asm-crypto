import Proofs.P256PointLoad.RISCVInvocation

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay SailRun)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)

structure SegmentState {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  image : ImageMap base s
  permissions : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  readable : ∀ p n, c.cpu.mem.canRead p n = true → s.mem.canRead p n = true

def SegmentState.initial {base : Addr} (c : Invocation base) : SegmentState c c.cpu :=
  ⟨c.image, fun _ => rfl, fun _ _ => id⟩

inductive Native {base : Addr} (c : Invocation base) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Native c s [] s
  | segment {i : Image} {s t : CPU} {events : List (List Access)}
      (entry : SegmentState c s) (path : Replay i.bytes (i.address base) s events t) : Native c s events t
  | append {s middle t : CPU} {first last : List (List Access)}
      (before : Native c s first middle) (after : Native c middle last t) : Native c s (first ++ last) t

inductive SailPath {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : SailPath env tick m s [] m s
  | segment {tick : Nat} {start final : Machine} {s t : CPU} {events : List (List Access)}
      (retired : SailRun env tick start s events final t) : SailPath env tick start s events final t
  | append {tick : Nat} {start mid final : Machine} {s middle t : CPU} {first last : List (List Access)}
      (before : SailPath env tick start s first mid middle)
      (after : SailPath env (tick + first.length) mid middle last final t) :
      SailPath env tick start s (first ++ last) final t

theorem Native.borrowed {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (path : Native c s events t) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess (borrowScope base c.cpu) (memoryEvent a) := by
  induction path with
  | nil => simp
  | segment call run => exact run.borrowed_accesses (c.permissions.preserved call.permissions)
  | append _ _ ihFirst ihLast =>
    intro e member a seen
    exact (List.mem_append.mp member).elim (fun h => ihFirst e h a seen) (fun h => ihLast e h a seen)

private theorem replay_frame {bytes : List (Array UInt8)} {base : Addr} {scope : BorrowScope}
    {s t : CPU} {events : List (List Access)} (run : Replay bytes base s events t)
    (permissions : ScopedPermissions scope s.mem) :
    (∀ p, t.mem.perm p = s.mem.perm p) ∧ ∀ p, ¬scope.exclusive p → t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | @step s t op events _ allowed _ ih =>
    have after := permissions.preserved (op.permissions s)
    obtain ⟨perms, outside⟩ := ih after
    refine ⟨fun p => (perms p).trans (op.permissions s p), ?_⟩
    intro p apart
    have safe : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun hit => apart (permissions.write p hit)
    exact (outside p apart).trans (op.protected_cell s p allowed safe)

theorem Native.frame {base : Addr} {c : Invocation base} {s t : CPU} {events} (path : Native c s events t) :
    (∀ p, t.mem.perm p = s.mem.perm p) ∧
      ∀ p, ¬(borrowScope base c.cpu).exclusive p → t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | segment geometry run => exact replay_frame run (c.permissions.preserved geometry.permissions)
  | append _ _ before after =>
    exact ⟨fun p => (after.1 p).trans (before.1 p), fun p apart => (after.2 p apart).trans (before.2 p apart)⟩

private theorem replay_readable {bytes : List (Array UInt8)} {base : Addr}
    {s t : CPU} {events : List (List Access)} (run : Replay bytes base s events t) (p : Addr) (n : Nat)
    (read : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact read
  | @step s t op events _ _ _ ih =>
    apply ih
    cases op with
    | core op => exact (op.memory_grants s p n).2 read
    | loadUnsignedWord | setIfZero | xorImmediate => exact read
    | branchNonnegative =>
      simp only [Crypto.AES128CTR.RISCV64.Op.step]
      split <;> exact read

theorem Native.keeps_readable {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (path : Native c s events t) (p : Addr) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | segment _ run => exact replay_readable run p n read
  | append _ _ before after => exact after (before read)

theorem Native.keeps_geometry {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (path : Native c s events t) (entry : SegmentState c s) : SegmentState c t := by
  obtain ⟨perms, memory⟩ := path.frame
  refine ⟨⟨?_, ?_⟩, fun p => (perms p).trans (entry.permissions p),
    fun p n read => path.keeps_readable p n (entry.readable p n read)⟩
  · intro i j fits
    have shared : (borrowScope base c.cpu).shared (i.address base + BitVec.ofNat 64 j) := by
      apply Or.inl
      exact ⟨i, (Crypto.ARM64.Imported.caller_region_contains_offset (i.region base)
        (c.placement i).window.noWrap j (by change j < byteLength i.bytes + 2; omega))⟩
    have apart : ¬(borrowScope base c.cpu).exclusive (i.address base + BitVec.ofNat 64 j) :=
      fun held => c.separated _ held shared
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (memory _ apart))).trans (entry.image.code i j fits)
  · intro i
    have same := allPerm_eq_of_perm perms (·.x) (i.address base) (byteLength i.bytes + 2)
    simpa only [Arm64.Memory.canExec, same] using entry.image.executable i

private theorem realize_segment {base : Addr} {c : Invocation base} {i : Image} {s t initial : CPU}
    {events : List (List Access)} (path : Replay i.bytes (i.address base) s events t)
    (geometry : SegmentState c s) (env : c.Environment) (tick : Nat)
    (agree : BorrowAgreement (borrowScope base c.cpu).protected s initial)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine initial) :
    ∃ final out, SailRun env.schedule tick machine initial events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (borrowScope base c.cpu).protected t out := by
  have held := image_held c i
  have borrowed := path.borrowed_accesses (c.permissions.preserved geometry.permissions)
  obtain ⟨out, scheduled, related⟩ := path.scheduled env.schedule tick agree
    (fun event member a seen => within_scope (borrowed event member a seen))
    (fun j h => held j (by omega))
  have checked := i.verified
  have code : ScheduledCode env.schedule i.bytes (i.address base) initial := by
    refine ⟨?_, ⟨(c.placement i).window, ?_, checked.packed⟩, fun off fits => held off (by omega), ?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans (geometry.image.code i j fits)
    · have same (j : Nat) (fits : j < byteLength i.bytes + 2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans (geometry.image.executable i)
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength i.bytes + 2) := env.schedule.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨m, retired, matchesOut, stable⟩ := scheduled.to_sail checked code env.ram borrowed board state
  exact ⟨m, out, retired, matchesOut, stable, related⟩

theorem Native.scheduled {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (path : Native c s events t) (env : c.Environment) (tick : Nat) {machine : Machine} {current : CPU}
    (board : ScalarBoard machine) (state : StateAgrees machine current)
    (agree : BorrowAgreement (borrowScope base c.cpu).protected s current) :
    ∃ final out, SailPath env.schedule tick machine current events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧ BorrowAgreement (borrowScope base c.cpu).protected t out := by
  induction path generalizing tick machine current with
  | nil => exact ⟨machine, current, .nil _ _ _, state, fun _ _ => rfl, agree⟩
  | segment geometry run =>
    obtain ⟨m, out, retired, view, system, related⟩ := realize_segment run geometry env tick agree board state
    exact ⟨m, out, .segment retired, view, system, related⟩
  | @append s middle t first last _ _ ihFirst ihLast =>
    obtain ⟨m, now, retiredFirst, viewFirst, systemFirst, relatedFirst⟩ := ihFirst tick board state agree
    obtain ⟨final, out, retiredLast, viewLast, systemLast, relatedLast⟩ :=
      ihLast (tick + first.length) (board.of_system systemFirst) viewFirst relatedFirst
    exact ⟨final, out, .append retiredFirst retiredLast, viewLast, systemFirst.trans systemLast, relatedLast⟩

end Crypto.P256.PointLoad.RISCV64
