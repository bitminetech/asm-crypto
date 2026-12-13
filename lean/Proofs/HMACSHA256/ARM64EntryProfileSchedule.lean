import Proofs.HMACSHA256.ARM64EntryProfileTrace
import Proofs.HMACSHA256.ARM64EntryKeySchedule
import Proofs.HMACSHA256.ARM64EntryProfileBorrow

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.ARM64.CallFrame (State)
open KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

inductive EntryScheduled (fast : Bool) (os : System) (base : Addr) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | small {tick s out trace}
      (run : RoutineScheduledSteps (programAt entry (routineAddress base entry)) env tick s trace out) :
      EntryScheduled fast os base env tick s trace out
  | full {tick s called normalized prepared hashed out front keyEvents copy finishEvents tail}
      (enter : RoutineScheduledSteps (programAt entry (routineAddress base entry)) env tick s front called)
      (keyRun : EntryKeyScheduled fast os (routineAddress base key) env (tick + front.length) called keyEvents normalized)
      (makeInner : RoutineScheduledSteps (programAt entry (routineAddress base entry)) env
        (tick + front.length + keyEvents.length) normalized copy prepared)
      (finishRun : FinishScheduledSteps fast os (routineAddress base finish) env
        (tick + front.length + keyEvents.length + copy.length) prepared finishEvents hashed)
      (exit : RoutineScheduledSteps (programAt entry (routineAddress base entry)) env
        (tick + front.length + keyEvents.length + copy.length + finishEvents.length) hashed tail out) :
      EntryScheduled fast os base env tick s (front ++ keyEvents ++ copy ++ finishEvents ++ tail) out

theorem ProfileEntrySerial.schedule_in_scope {fast os base s k m extent capacity authority ownScope trace out}
    {scope : BorrowScope}
    (path : ProfileEntrySerial fast os base s k m extent capacity authority ownScope trace out)
    (env : BorrowEnvironment scope (fun _ => True))
    (owns : ∀ e ∈ trace, CallAccess scope (observedAccessEvent e)) (live : out.cpu.status = .Running)
    (code : ∀ i < (program (profileEntrySHA fast os base)).code.length,
      scope.protected (profileEntrySHA fast os base + BitVec.ofNat 64 i))
    (tick : Nat) (initial : Arm64.State) (projection : CPUProjection s.cpu = CPUProjection initial)
    (keptInitial : SameCellsOn scope.protected s.cpu.mem initial.mem) :
    ∃ scheduled, EntryScheduled fast os base env tick initial trace scheduled ∧
      CPUProjection out.cpu = CPUProjection scheduled ∧ SameCellsOn scope.protected out.cpu.mem scheduled.mem := by
  cases path with
  | small _ run _ =>
    obtain ⟨result, executed, regs, memory⟩ := run.schedule env owns live tick initial projection keptInitial
    exact ⟨result, .small executed, regs, memory⟩
  | full _ front _ _ keyReady keyRun _ _ keyLive _ _ mid _ _ finishReady body _ finishRun _ finishLive tail _ =>
    have keyCode : ∀ i < (program (relocatedKeyTarget os fast (routineAddress base key))).code.length,
        scope.protected (relocatedKeyTarget os fast (routineAddress base key) + BitVec.ofNat 64 i) := by
      rw [entry_profile_shared_sha]
      exact code
    let firstTick := tick + (entryPrefixEvents base s.cpu capacity m.bytes.size ++
      entryKeyCallEvents base (s.cpu.sp - 160#64)).length
    obtain ⟨called, enter, entryRegs, entryMemory⟩ := front.schedule env
      (fun e h => owns e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))))
      keyReady tick initial projection keptInitial
    obtain ⟨normalized, keyed, keyRegs, keyMemory⟩ := keyRun.schedule env
      (fun e h => owns e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
      keyLive keyCode firstTick called entryRegs entryMemory
    obtain ⟨prepared, copied, innerRegs, innerMemory⟩ := mid.schedule env
      (fun e h => owns e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
      finishReady.live _ normalized keyRegs keyMemory
    obtain ⟨hashed, finished, hashRegs, hashMemory⟩ := finishRun.schedule env
      (fun e h => owns e (List.mem_append_left _ (List.mem_append_right _ h)))
      finishLive code _ prepared innerRegs innerMemory
    obtain ⟨result, finishedReturn, resultRegs, resultMemory⟩ := tail.schedule env
      (fun e h => owns e (List.mem_append_right _ h)) live _ hashed hashRegs hashMemory
    exact ⟨result, .full enter keyed copied finished finishedReturn, resultRegs, resultMemory⟩

theorem profile_entry_scheduled_in_scope {fast os base s k m kn mn capacity authority}
    (caller : ProfileEntryCaller fast os base s.cpu k m kn mn capacity authority)
    {scope : BorrowScope} (covered : NestedScope (profileEntryScope fast os base s.cpu kn mn capacity) scope)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (initial : Arm64.State)
    (projection : CPUProjection s.cpu = CPUProjection initial)
    (keptInitial : SameCellsOn scope.protected s.cpu.mem initial.mem) :
    ∃ serial actual trace,
      ProfileEntrySerial fast os base s k m kn capacity authority (profileEntryScope fast os base s.cpu kn mn capacity) trace serial ∧
      ProfileEntryResult fast s.cpu serial.cpu k m capacity ∧ serial.fpcr = s.fpcr ∧
      EntryScheduled fast os base env tick initial trace actual ∧
      (∀ e ∈ trace, CallAccess scope (observedAccessEvent e)) ∧
      CPUProjection serial.cpu = CPUProjection actual ∧
      SameCellsOn scope.protected serial.cpu.mem actual.mem := by
  let innerScope := profileEntryScope fast os base s.cpu kn mn capacity
  let viewed : State := ⟨s.cpu.setMem (finishRestrictedMemory innerScope s.cpu.mem), s.fpcr⟩
  obtain ⟨restricted, permissions⟩ := profile_entry_restricted_caller caller
  obtain ⟨serial, trace, path, result, fpcr⟩ := profile_entry_serial fast os base s k m kn mn capacity authority caller
  obtain ⟨alternative, altTrace, alternate, altResult, _⟩ :=
    profile_entry_serial fast os base viewed k m kn mn capacity authority restricted
  have same := path.same_trace alternate ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have owned := alternate.owned permissions altResult.live
  rw [← same] at owned
  have code (i : Nat) (hi : i < (program (profileEntrySHA fast os base)).code.length) :
      innerScope.protected (profileEntrySHA fast os base + BitVec.ofNat 64 i) := by
    rw [program_code_length] at hi
    have enough : 896 ≤ (profileEntrySHAText fast os base).bytes := by cases fast; exact Nat.le_refl 896; exact (show 896 ≤ 960 by decide)
    have hit := caller_region_contains_offset (profileEntrySHAText fast os base) caller.shaTextValid i (hi.trans_le enough)
    cases fast <;> exact .inl (.inl (.inr (.inr (.inr hit))))
  have outside e h := lift_sha_access (owned e h) covered.readable covered.writable
  obtain ⟨actual, ran, regs, cells⟩ := path.schedule_in_scope env outside result.live
    (fun i h => covered.readable _ (code i h)) tick initial projection keptInitial
  exact ⟨serial, actual, trace, path, result, fpcr, ran, outside, regs, cells⟩

theorem profile_entry_scheduled {fast os base s k m kn mn capacity authority}
    (caller : ProfileEntryCaller fast os base s.cpu k m kn mn capacity authority)
    (env : BorrowEnvironment (profileEntryScope fast os base s.cpu kn mn capacity) (fun _ => True)) (tick : Nat) :
    ∃ serial actual trace,
      ProfileEntrySerial fast os base s k m kn capacity authority (profileEntryScope fast os base s.cpu kn mn capacity) trace serial ∧
      ProfileEntryResult fast s.cpu serial.cpu k m capacity ∧ serial.fpcr = s.fpcr ∧
      EntryScheduled fast os base env tick s.cpu trace actual ∧
      (∀ e ∈ trace, CallAccess (profileEntryScope fast os base s.cpu kn mn capacity) (observedAccessEvent e)) ∧
      CPUProjection serial.cpu = CPUProjection actual ∧
      SameCellsOn (profileEntryScope fast os base s.cpu kn mn capacity).protected serial.cpu.mem actual.mem := by
  exact profile_entry_scheduled_in_scope caller ⟨fun _ h => h, fun _ h => h⟩ env tick s.cpu rfl
    (fun _ _ => rfl)

end Crypto.HMACSHA256.ARM64
