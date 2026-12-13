import Proofs.HMACSHA256.ARM64EntryKeyPath
import Proofs.HMACSHA256.ARM64FinishSchedule

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Reference
open Crypto.ARM64.CallFrame (State)
open KeyProfile (System armKey)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

inductive EntrySHAExecution {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (target : Addr) : Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | scalar {tick s out events} (n : Nat)
      (run : ScheduledWords env target tick (wholeCallCode (BitVec.ofNat 64 n)) s out events) :
      EntrySHAExecution env target tick s events out
  | accelerated {tick s out events}
      (run : Crypto.ARM64.SHA.runScheduled target (acceleratedKeySHAEnvironment env)
        events.length tick s = some (out, events)) :
      EntrySHAExecution env target tick s (events.map Crypto.ARM64.SHA.Event.observation) out

theorem FinishSHAExecution.entry_schedule {fast base s out input trace}
    (run : FinishSHAExecution fast base s out input trace) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ e ∈ trace, CallAccess scope (observedAccessEvent e))
    (code : ∀ i < (program base).code.length, scope.protected (base + BitVec.ofNat 64 i))
    (tick : Nat) (actual : Arm64.State) (cpu : CPUProjection s.cpu = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.cpu.mem actual.mem) :
    ∃ result, EntrySHAExecution env base tick actual trace result ∧
      CPUProjection out.cpu = CPUProjection result ∧ SameCellsOn scope.protected out.cpu.mem result.mem := by
  cases fast
  · have executed := run.1
    obtain ⟨extent, entry⟩ := executed.caller
    let words := wholeCallCode (BitVec.ofNat 64 input.bytes.size)
    have raw := fetch_observed_raw_execution words s.cpu out.cpu trace executed.trace
    have path := whole_call_staticPath base s.cpu input.bytes (caller_entry_inputs _ _ _ _ entry)
      out.cpu raw executed.running
    have protectedAccess : ProtectedPath scope.protected words s.cpu := by
      apply protectedPath_of_observations _ _ _ _ _ executed.trace
      intro e member access present i bound
      have grant := owned e member
      cases kind : access.write
      · exact grant.1 _ (.inr ⟨access, present, kind, i, bound, rfl⟩)
      · exact .inr (grant.2.1 _ ⟨access, present, kind, i, bound, rfl⟩)
    obtain ⟨after, scheduled, regs, memory, _⟩ := schedule_serial_observed env
      always_enabled_cpu_invariant base code words tick s.cpu out.cpu actual trace
      cpu cells entry.loaded (whole_call_permitted _) path raw executed.running
      (enabled_true_path _ _ _ raw) protectedAccess executed.trace
    exact ⟨after, .scalar input.bytes.size scheduled, regs, memory⟩
  · obtain ⟨events, _, executed, rfl⟩ := run
    have footprint : Crypto.ARM64.SHA.Footprint scope.protected events := by
      intro e member
      have access := owned e.observation (List.mem_map_of_mem member)
      refine ⟨fun i h => access.1 _ (.inl ⟨i, h, rfl⟩), ?_⟩
      intro a mem i h
      cases kind : a.write
      · exact access.1 _ (.inr ⟨a, mem, kind, i, h, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, mem, kind, i, h, rfl⟩)
    obtain ⟨after, scheduled, regs, memory⟩ := executed.run_scheduled footprint
      (acceleratedKeySHAEnvironment env) tick actual cpu cells
    exact ⟨after, .accelerated scheduled, regs, memory⟩

inductive EntryKeyScheduled (fast : Bool) (os : System) (base : Addr) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | short {tick s out events}
      (run : RoutineScheduledSteps (programAt (armKey os fast) base) env tick s events out) :
      EntryKeyScheduled fast os base env tick s events out
  | long {tick s entered after out first hash last}
      (front : RoutineScheduledSteps (programAt (armKey os fast) base) env tick s first entered)
      (call : EntrySHAExecution env (relocatedKeyTarget os fast base) (tick + first.length) entered hash after)
      (endSteps : RoutineScheduledSteps (programAt (armKey os fast) base) env
        (tick + first.length + hash.length) after last out) :
      EntryKeyScheduled fast os base env tick s (first ++ hash ++ last) out

theorem EntryKeyPath.schedule {fast os base s input extent authority trace out}
    (path : EntryKeyPath fast os base s input extent authority trace out) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ e ∈ trace, CallAccess scope (observedAccessEvent e)) (live : out.cpu.status = .Running)
    (code : ∀ i < (program (relocatedKeyTarget os fast base)).code.length,
      scope.protected (relocatedKeyTarget os fast base + BitVec.ofNat 64 i))
    (tick : Nat) (actual : Arm64.State) (cpu : CPUProjection s.cpu = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.cpu.mem actual.mem) :
    ∃ result, EntryKeyScheduled fast os base env tick actual trace result ∧
      CPUProjection out.cpu = CPUProjection result ∧ SameCellsOn scope.protected out.cpu.mem result.mem := by
  cases path with
  | short _ run =>
    obtain ⟨result, ran, regs, mem⟩ := run.schedule env owned live tick actual cpu cells
    exact ⟨result, .short ran, regs, mem⟩
  | @long entered after _ hashEvents long first sha _ _ _ _ _ hash last =>
    have firstLive : entered.cpu.status = .Running := by
      cases fast
      · exact (show CallerEntry _ _ _ _ from sha).running
      · exact (show Crypto.ARM64.SHA.CallerEntry _ _ _ _ _ from sha).running
    let entryTick := tick + (acceleratedKeyLongPrefix base s.cpu ++
      [profileKeyBLTrace fast os base (s.cpu.sp - 96#64)]).length
    obtain ⟨called, ranBefore, regsBefore, memBefore⟩ := first.schedule env
      (fun e h => owned e (List.mem_append_left _ (List.mem_append_left _ h))) firstLive tick actual cpu cells
    obtain ⟨after, ranHash, regsAfter, memAfter⟩ := hash.entry_schedule env
      (fun e h => owned e (List.mem_append_left _ (List.mem_append_right _ h))) code entryTick called regsBefore memBefore
    obtain ⟨result, ranLast, regs, mem⟩ := last.schedule env
      (fun e h => owned e (List.mem_append_right _ h)) live (entryTick + hashEvents.length) after regsAfter memAfter
    exact ⟨result, .long ranBefore ranHash ranLast, regs, mem⟩

end Crypto.HMACSHA256.ARM64
