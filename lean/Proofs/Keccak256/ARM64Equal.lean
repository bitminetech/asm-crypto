import Proofs.Keccak256.ARM64Memory
import Proofs.Keccak256.ARM64Count
import Proofs.HMACSHA256.BorrowedNative
import Reference.Keccak256

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open EthLib.Cryptography.Hash.Keccak (RATE_256)

structure Invocation (base : Address) where
  cpu : Arm64.State
  fpcr : BitVec 32
  message : Crypto.Reference.ByteList
  extent : Nat
  caller : MemoryEntry base cpu message extent (machineAuthority cpu.mem)
  loaded : (program base).CodeLoaded cpu.mem

def Invocation.memory {base : Address} (call : Invocation base) : CallMemory :=
  callMemory base call.cpu call.extent

def Invocation.view {base : Address} (call : Invocation base) : Arm64.State :=
  logicalState call.memory call.message call.cpu

def Invocation.bound {base : Address} (call : Invocation base) : Nat :=
  8208 + 7351 * (call.message.bytes.size / RATE_256)

structure Result {base : Address} (call : Invocation base) (out : Arm64.State) : Prop where
  status : out.readReg64 .x0 = BitVec.ofNat 64 (Crypto.Reference.keccak256 call.message).1
  returns : out.pc = call.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  digest : memoryBytes32 out.mem (call.cpu.readReg64 .x1) =
    (Crypto.Reference.keccak256 call.message).2.map UInt8.toBitVec
  preservesBorrowed : ∀ p, call.memory.scope.protected p →
    ¬call.memory.frame.Contains p → ¬call.memory.digest.Contains p → out.mem.cells p = call.cpu.mem.cells p
  permissions : ∀ p, call.memory.scope.protected p → out.mem.perm p = call.cpu.mem.perm p

def Invocation.Schedule {base : Address} (call : Invocation base) :=
  BorrowEnvironment call.memory.scope (fun _ => True)

def Invocation.Execution {base : Address} (call : Invocation base) (environment : call.Schedule)
    (events : List InstructionObservation) (out : CallFrame.State) : Prop :=
  ScheduledExecution base environment 0 ⟨call.cpu, call.fpcr⟩ events out ∧
    ObservedDataFootprint (call.memory.reads call.message) call.memory.scope.exclusive events

/-- Each admitted instruction's cost in the declared timing model can be
computed from its permitted architectural observation. -/
private theorem ScheduledExecution.permissions {base : Address} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick start out events}
    (run : ScheduledExecution base env tick start events out) :
    ∀ p, scope.protected p → out.cpu.mem.perm p = start.cpu.mem.perm p := by
  induction run with
  | nil => exact fun _ _ => rfl
  | @step tick s out i rest allowed running fetched global safe tail ih =>
    intro p held
    have keeps := env.cells tick s.cpu trivial p held
    exact (ih p held).trans ((permitted_preserves_permissions i allowed (env.advance tick s.cpu) p).trans
      (by simp only [Arm64.Memory.perm, keeps]))

structure TimingProfile where
  cost : Arm64.Instr → Arm64.State → Nat
  observedCost : InstructionObservation → Nat
  law : ∀ i s, permittedInstruction i = true → cost i s = observedCost (instructionObservation i s)

def TimingProfile.traceCost (profile : TimingProfile) (events : List InstructionObservation) : Nat :=
  (events.map profile.observedCost).sum

inductive CostedExecution (base : Address) (profile : TimingProfile) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → CallFrame.State → List InstructionObservation → CallFrame.State → Nat → Prop where
  | nil (tick : Nat) (s : CallFrame.State) : CostedExecution base profile env tick s [] s 0
  | step {tick : Nat} {s out : CallFrame.State} {i : Arm64.Instr} {rest : List InstructionObservation}
      {cost : Nat}
      (allowed : permittedInstruction i = true)
      (running : (env.advance tick s.cpu).status = .Running)
      (fetched : (program base).fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some i)
      (global : GlobalTail (Arm64.execInstWithSvc Arm64.noSyscalls i (env.advance tick s.cpu)) =
        GlobalTail (env.advance tick s.cpu))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation i (env.advance tick s.cpu))) (env.event tick s.cpu))
      (tail : CostedExecution base profile env (tick + 1)
        ⟨Arm64.execInstWithSvc Arm64.noSyscalls i (env.advance tick s.cpu), s.fpcr⟩ rest out cost) :
      CostedExecution base profile env tick s (instructionObservation i (env.advance tick s.cpu) :: rest) out
        (profile.cost i (env.advance tick s.cpu) + cost)

theorem ScheduledExecution.costed {base : Address} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s out : CallFrame.State}
    {events : List InstructionObservation} (run : ScheduledExecution base env tick s events out)
    (profile : TimingProfile) : CostedExecution base profile env tick s events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih =>
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← profile.law _ _ allowed]
    exact .step allowed running fetched global safe ih

theorem CostedExecution.erase {base : Address} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {profile : TimingProfile} {tick s events out cost}
    (run : CostedExecution base profile env tick s events out cost) :
    ScheduledExecution base env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih => exact .step allowed running fetched global safe ih

private def instructionUnits : TimingProfile := ⟨fun _ _ => 1, fun _ => 1, fun _ _ _ => rfl⟩

private theorem trace_length (code : List Arm64.Instr) (cpu : Arm64.State) :
    (trace code cpu).length = code.length := by
  induction code generalizing cpu with
  | nil => rfl
  | cons i tail ih => simp only [trace, List.length_cons, ih]

private theorem transport_result {base : Address} (call : Invocation base) (serial out : Arm64.State)
    (projected : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn call.memory.scope.protected serial.mem out.mem)
    (perms : ∀ p, call.memory.scope.protected p → out.mem.perm p = call.cpu.mem.perm p)
    (status : serial.readReg64 .x0 = 0#64)
    (link : serial.pc = call.cpu.readReg64 .lr)
    (live : serial.status = .Running) (abi : ModeledCPUABI call.cpu serial)
    (digest : memoryBytes32 serial.mem (call.cpu.readReg64 .x1) =
      (Crypto.Reference.keccak256 call.message).2.map UInt8.toBitVec)
    (exterior : ∀ p, OutsideFrameWords (frameBase call.cpu) p →
      32 ≤ (p - call.cpu.readReg64 .x1).toNat → serial.mem.cells p = call.cpu.mem.cells p) :
    Result call out := by
  have reg (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) projected).symm
  have pcout : out.pc = serial.pc := by simpa only [projection_pc] using (congrArg Arm64.State.pc projected).symm
  have liveOut : out.status = serial.status := by
    simpa only [projection_status] using (congrArg Arm64.State.status projected).symm
  refine ⟨?_, pcout.trans link, liveOut.trans live, ?_, ?_, ?_, perms⟩
  · exact (reg .x0).trans status
  · have projectedABI := congrArg (fun s => (nonvolatile s, s.sp, s.vregs, s.fpsr, s.tpidrEl0)) projected
    have restored := congrArg Prod.fst projectedABI
    exact ⟨restored.symm.trans abi.nonvolatile, (congrArg Arm64.State.sp projected).symm.trans abi.stack,
      (congrArg Arm64.State.vregs projected).symm.trans abi.vectors,
      (congrArg Arm64.State.fpsr projected).symm.trans abi.fpsr,
      (congrArg Arm64.State.tpidrEl0 projected).symm.trans abi.threadPointer⟩
  · have readMatch : memoryBytes32 out.mem (call.cpu.readReg64 .x1) =
        memoryBytes32 serial.mem (call.cpu.readReg64 .x1) := by
      apply Vector.ext
      intro i within
      have owned := caller_region_contains_offset call.memory.digest call.caller.memory.digestValid i within
      simp only [memoryBytes32, Vector.getElem_ofFn]
      exact read8_of_cell _ (cells _ (.inr (.inl owned))).symm
    exact readMatch.trans digest
  · intro p held outsideFrame outsideDigest
    have frame := caller_outside_delta call.memory.frame call.caller.memory.frameValid p outsideFrame
    have disjointStack : OutsideFrameWords (frameBase call.cpu) p := by
      intro slot fit k hit
      change 400 ≤ (p - frameBase call.cpu).toNat at frame
      rw [hit, wordAddress_distance _ (by omega)] at frame
      have := k.isLt
      omega
    have away := caller_outside_delta call.memory.digest call.caller.memory.digestValid p outsideDigest
    exact (cells p held).symm.trans (exterior p disjointStack away)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem call_under_schedule {base : Address} {code : List Arm64.Instr}
    (identified : roundCode = some code) (call : Invocation base) (env : call.Schedule) :
    ∃ out events, call.Execution env events out ∧ events.length ≤ call.bound ∧
      (Result call out.cpu ∧ out.fpcr = call.fpcr) ∧
      (∀ e ∈ events, CallAccess call.memory.scope (observedAccessEvent e)) ∧
      events = trace (callCode code call.message.bytes) call.view := by
  obtain ⟨entry, separate⟩ := original_call_entry call.caller
  obtain ⟨events, run, _, status, stack, link, live, digest, exterior⟩ :=
    native_call_returns identified call.cpu call.message entry call.loaded separate
  obtain ⟨_, _, _, _, _, _, path⟩ := decoded_call_matches identified call.cpu call.message entry separate
  let serial := runRoundCode (callCode code call.message.bytes) call.cpu
  have ordinary : (callCode code call.message.bytes).all permittedInstruction = true := path.permitted
  have abi : ModeledCPUABI call.cpu serial := native_call_abi path run stack
  obtain ⟨viewEntry, viewSeparate⟩ := logical_call_entry call.caller
  obtain ⟨viewEvents, viewRun, _, _, _, _, _, _, _⟩ :=
    native_call_returns identified call.view call.message viewEntry (logical_code call.caller) viewSeparate
  have scope : Crypto.HMACSHA256.ARM64.ScopedPermissions call.memory.scope call.view.mem :=
    scoped_memory (m := call.cpu.mem) call.caller.memory
  have viewPublic : SamePublicCall call.view call.cpu call.message call.message :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have sameTrace : viewEvents = events := viewRun.observed_trace.trans
    ((call_public_trace identified viewEntry entry viewPublic viewSeparate separate).trans run.observed_trace.symm)
  have owned : ∀ e ∈ events, CallAccess call.memory.scope (observedAccessEvent e) := by
    rw [← sameTrace]
    exact viewRun.borrowed_accesses ordinary scope
  obtain ⟨out, scheduled, projected, cells⟩ :=
    run.scheduleOwned ordinary env owned 0 call.cpu call.fpcr rfl (fun _ _ => rfl)
  have result : Result call out :=
    transport_result call serial out projected cells scheduled.permissions status link live abi digest exterior
  have footprint : ObservedDataFootprint (call.memory.reads call.message) call.memory.scope.exclusive events := by
    rw [← sameTrace]
    exact viewRun.memory_safe ordinary _ _ (fun _ => read_bound) (fun _ => write_bound)
  have traceEq : events = trace (callCode code call.message.bytes) call.view :=
    sameTrace.symm.trans viewRun.observed_trace
  have bound : events.length ≤ call.bound := by
    rw [traceEq, trace_length]
    exact instruction_limit identified call.message.bytes
  exact ⟨⟨out, call.fpcr⟩, events, ⟨scheduled, footprint⟩, bound, ⟨result, scheduled.preservesFPCR⟩, owned, traceEq⟩

def specification : BorrowedNative where
  State := CallFrame.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Schedule
  Profile := fun _ => TimingProfile
  scope := fun c => c.memory.scope
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result := fun c out => Result c out.cpu ∧ out.fpcr = c.fpcr
  stepBound := Invocation.bound
  scheduled := Invocation.Execution
  costed := fun {base} c env profile events out cost =>
    CostedExecution base profile env 0 ⟨c.cpu, c.fpcr⟩ events out cost ∧
      ObservedDataFootprint (c.memory.reads c.message) c.memory.scope.exclusive events
  samePublic a b := SamePublicCall a.cpu b.cpu a.message b.message

namespace keccak256

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
theorem equal : Stateless.Equal requirements := by
  have observed : ∃ code, roundCode = some code := by
    exact Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨code, decoded⟩ := observed
  refine specification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, events, run, bound, result, allowed, _⟩ := call_under_schedule decoded call env
    exact ⟨out, events, run, bound, result, fun event hit access seen =>
      (List.mem_singleton.mp seen).symm ▸ allowed event hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, ranA, _, _, _, traceA⟩ := call_under_schedule decoded a envA
    obtain ⟨outB, eventsB, ranB, _, _, _, traceB⟩ := call_under_schedule decoded b envB
    obtain ⟨left, separateA⟩ := logical_call_entry a.caller
    obtain ⟨right, separateB⟩ := logical_call_entry b.caller
    change SamePublicCall a.cpu b.cpu a.message b.message at same
    have publicView : SamePublicCall a.view b.view a.message b.message :=
      ⟨same.stack, same.input, same.output, same.link, same.offset, same.count⟩
    have publicTrace := call_public_trace decoded left right publicView separateA separateB
    have observations := traceA.trans (publicTrace.trans traceB.symm)
    rw [← observations] at ranB
    exact ⟨outA, outB, eventsA, profile.traceCost eventsA,
      ⟨ranA.1.costed profile, ranA.2⟩, ⟨ranB.1.costed profile, ranB.2⟩⟩
  · intro base call env profile events out cost run
    exact ⟨run.1.erase, run.2⟩

end keccak256
end Crypto.Keccak256.ARM64
