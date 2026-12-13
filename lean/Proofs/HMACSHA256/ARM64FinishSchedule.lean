import Proofs.HMACSHA256.ARM64FinishProfilePair
import Proofs.HMACSHA256.ARM64FinishLocalBorrow

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline FinishProfile
open Crypto.ARM64.CallFrame (State)
open KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

inductive FinishScheduledSteps (fast : Bool) (os : System) (base : Addr) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | localSteps {tick s out trace}
      (run : RoutineScheduledSteps (programAt (armFinish os fast) base) env tick s trace out) :
      FinishScheduledSteps fast os base env tick s trace out
  | scalar {tick s out trace} (input : ByteList)
      (variant : fast = false)
      (run : ScheduledWords env (armSHATarget os fast base) tick
        (wholeCallCode (BitVec.ofNat 64 input.bytes.size)) s out trace) :
      FinishScheduledSteps fast os base env tick s trace out
  | accelerated {tick s out trace} (variant : fast = true)
      (run : Crypto.ARM64.SHA.runScheduled (armSHATarget os fast base)
        (acceleratedKeySHAEnvironment env) trace.length tick s = some (out, trace)) :
      FinishScheduledSteps fast os base env tick s (trace.map Crypto.ARM64.SHA.Event.observation) out
  | append {tick s mid out left right}
      (a : FinishScheduledSteps fast os base env tick s left mid)
      (b : FinishScheduledSteps fast os base env (tick + left.length) mid right out) :
      FinishScheduledSteps fast os base env tick s (left ++ right) out

private theorem FinishSerialSteps.running_start {fast os base s out trace}
    (run : FinishSerialSteps fast os base s trace out) (live : out.cpu.status = .Running) :
    s.cpu.status = .Running := by
  induction run with
  | localSteps h =>
    cases h with
    | nil => exact live
    | step _ ready => exact ready
  | sha h =>
    cases fast
    · exact h.1.started
    · obtain ⟨_, _, observed, _⟩ := h
      exact observed.running_before_return
  | append a b ia ib => exact ia (ib live)

private theorem FinishSerialSteps.schedule {fast os base s out trace}
    (run : FinishSerialSteps fast os base s trace out) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ e ∈ trace, CallAccess scope (observedAccessEvent e)) (live : out.cpu.status = .Running)
    (code : ∀ i < (program (armSHATarget os fast base)).code.length,
      scope.protected (armSHATarget os fast base + BitVec.ofNat 64 i))
    (tick : Nat) (actual : Arm64.State) (cpu : CPUProjection s.cpu = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.cpu.mem actual.mem) :
    ∃ result, FinishScheduledSteps fast os base env tick actual trace result ∧
      CPUProjection out.cpu = CPUProjection result ∧ SameCellsOn scope.protected out.cpu.mem result.mem := by
  induction run generalizing actual tick with
  | localSteps steps =>
    obtain ⟨out, local_, regs, mem⟩ := steps.schedule env owned live tick actual cpu cells
    exact ⟨out, .localSteps local_, regs, mem⟩
  | @sha s out message trace run =>
    cases fast
    · have executed := run.1
      obtain ⟨extent, entry⟩ := executed.caller
      let target := armSHATarget os false base
      let words := wholeCallCode (BitVec.ofNat 64 message.bytes.size)
      have raw := fetch_observed_raw_execution words s.cpu out.cpu trace executed.trace
      have path := whole_call_staticPath target s.cpu message.bytes (caller_entry_inputs _ _ _ _ entry)
        out.cpu raw executed.running
      have protectedAccess : ProtectedPath scope.protected words s.cpu := by
        apply protectedPath_of_observations _ _ _ _ _ executed.trace
        intro e member access present i bound
        have grant := owned e member
        cases kind : access.write
        · exact grant.1 _ (.inr ⟨access, present, kind, i, bound, rfl⟩)
        · exact .inr (grant.2.1 _ ⟨access, present, kind, i, bound, rfl⟩)
      obtain ⟨after, scheduled, regs, memory, _⟩ := schedule_serial_observed env
        always_enabled_cpu_invariant target code words tick s.cpu out.cpu actual trace
        cpu cells entry.loaded (whole_call_permitted _) path raw executed.running
        (enabled_true_path _ _ _ raw) protectedAccess executed.trace
      exact ⟨after, .scalar message rfl scheduled, regs, memory⟩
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
      exact ⟨after, .accelerated rfl scheduled, regs, memory⟩
  | @append s mid out left right front back frontIH backIH =>
    have alive := back.running_start live
    obtain ⟨middle, frontRun, midCPU, midCells⟩ := frontIH (fun e h => owned e (List.mem_append_left _ h))
      alive tick actual cpu cells
    obtain ⟨result, backRun, regs, memory⟩ := backIH (fun e h => owned e (List.mem_append_right _ h))
      live (tick + left.length) middle midCPU midCells
    exact ⟨result, .append frontRun backRun, regs, memory⟩


theorem ProfileFinishBody.same_complete_trace {fast os base} {s t out other : State} {a b k0 k1}
    (left : ProfileFinishBody fast os base ⟨enteredState s.cpu 224#64, s.fpcr⟩ out a k0)
    (right : ProfileFinishBody fast os base ⟨enteredState t.cpu 224#64, t.fpcr⟩ other b k1)
    (same : FinishPublic s.cpu t.cpu a b) : left.trace = right.trace := by
  obtain ⟨pre, first, mid, last⟩ := left.same_trace right same
  simp only [ProfileFinishBody.trace, pre, first, mid, last, same.pc, same.sp, same.link]

private theorem FinishSHAEntry.finish_regions {fast target s input extent authority}
    (entry : FinishSHAEntry fast target s input extent authority) :
    (⟨finishSHAStart fast s, finishSHALower fast⟩ : Region).Valid ∧ (callerOutput s).Valid := by
  cases fast
  · exact ⟨(show CallerEntry _ _ _ _ from entry).stackValid, (show CallerEntry _ _ _ _ from entry).outputValid⟩
  · have accelerated : Crypto.ARM64.SHA.CallerEntry target s input extent authority := entry
    exact ⟨accelerated.memory.frameValid, accelerated.memory.digestValid⟩

private theorem FinishSHAExecution.finish_owned {fast target s out input extent authority scope trace}
    (run : FinishSHAExecution fast target s out input trace)
    (entry : FinishSHAEntry fast target s.cpu input extent authority)
    (grant : FinishNestedAuthority fast target s.cpu extent authority scope) :
    ∀ e ∈ trace, CallAccess scope (observedAccessEvent e) := by
  cases fast
  · exact finish_scalar_sha_owned entry run.1 grant
  · obtain ⟨events, _, observed, rfl⟩ := run
    intro e member
    obtain ⟨actual, isMember, rfl⟩ := List.mem_map.mp member
    exact finish_accelerated_sha_owned entry observed grant actual isMember

private theorem finish_scoped_trace {fast os base} {s out bodyOut : State} {inner key extent authority}
    (caller : ProfileFinishCaller fast os base s.cpu inner key extent authority)
    (body : ProfileFinishBody fast os base ⟨enteredState s.cpu 224#64, s.fpcr⟩ bodyOut inner key)
    (witness : FinishLocalWitness fast os base s out bodyOut inner key body)
    (origExtent : body.extent = extent) (origAuthority : body.authority = authority)
    (lastLive : out.cpu.status = .Running)
    (permissions : ScopedPermissions (profileFinishScope fast os base s.cpu extent) s.cpu.mem) :
    ∀ e ∈ body.trace, CallAccess (profileFinishScope fast os base s.cpu extent) (observedAccessEvent e) := by
  obtain ⟨innerAuthority, outerAuthority⟩ := body.nested_authority caller origExtent origAuthority
  obtain ⟨innerStack, innerOut⟩ := body.innerEntry.finish_regions
  obtain ⟨outerStack, outerOut⟩ := body.outerEntry.finish_regions
  have pro := witness.enter.append witness.invoke
  have beforeInner := pro.finish_scoped permissions
  have afterInner := body.innerResult.finish_scoped innerAuthority beforeInner innerStack innerOut
  have beforeOuter := witness.middle.finish_scoped afterInner
  have afterOuter := body.outerResult.finish_scoped outerAuthority beforeOuter outerStack outerOut
  have proOwned := pro.finish_owned permissions (by
    have entry := body.innerEntry
    cases fast
    · exact (show CallerEntry _ _ _ _ from entry).running
    · exact (show Crypto.ARM64.SHA.CallerEntry _ _ _ _ _ from entry).running)
  have midOwned := witness.middle.finish_owned afterInner (by
    have entry := body.outerEntry
    cases fast
    · exact (show CallerEntry _ _ _ _ from entry).running
    · exact (show Crypto.ARM64.SHA.CallerEntry _ _ _ _ _ from entry).running)
  have innerOwned := body.innerRun.finish_owned body.innerEntry innerAuthority
  have outerOwned := body.outerRun.finish_owned body.outerEntry outerAuthority
  have retOwned := witness.leave.finish_owned afterOuter lastLive
  intro e he
  simp only [ProfileFinishBody.trace, List.mem_append] at he
  rcases he with (((((front | invoke) | first) | middle) | last) | ret)
  · exact proOwned e (List.mem_append_left _ front)
  · exact proOwned e (List.mem_append_right _ invoke)
  · exact innerOwned e first
  · exact midOwned e middle
  · exact outerOwned e last
  · exact retOwned e ret

private theorem ProfileFinishResult.resume {s serial out : State} {inner key} {scope : BorrowScope}
    (result : ProfileFinishResult s serial inner key) (valid : (finishMac s.cpu).Valid)
    (owned : ∀ p, (finishMac s.cpu).Contains p → scope.protected p)
    (cpu : CPUProjection serial.cpu = CPUProjection out.cpu)
    (cells : SameCellsOn scope.protected serial.cpu.mem out.cpu.mem) (fpcr : serial.fpcr = out.fpcr) :
    ProfileFinishResult s out inner key := by
  refine ⟨(congrArg Arm64.State.pc cpu).symm.trans result.pc,
    (congrArg Arm64.State.sp cpu).symm.trans result.stack,
    (congrArg Arm64.State.status cpu).symm.trans result.live,
    (congrArg (·.readReg64 .x0) cpu).symm.trans result.status, fpcr.symm.trans result.fpcr,
    ?_, ?_, ?_⟩
  · exact ⟨(congrArg (·.readReg64 (.gpr 18#5)) cpu).symm.trans result.platform.x18,
      (fun r lo hi => (congrArg (·.readVReg128 r) cpu).symm.trans (result.platform.vectors r lo hi)),
      (congrArg Arm64.State.fpsr cpu).symm.trans result.platform.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans result.platform.tls⟩
  · exact fun i => (congrArg (·.readReg64 (savedRegister i.val)) cpu).symm.trans (result.saved i)
  · rw [← result.digest]
    apply Vector.ext
    intro i hi
    simp only [memoryBytes32, Vector.getElem_ofFn]
    have hit := caller_region_contains_offset (finishMac s.cpu) valid i hi
    exact read8_of_cell _ (cells _ (owned _ hit)).symm

theorem profile_finish_scheduled {fast os base} {s : State} {inner key extent authority}
    (caller : ProfileFinishCaller fast os base s.cpu inner key extent authority)
    (env : BorrowEnvironment (profileFinishScope fast os base s.cpu extent) (fun _ => True)) (tick : Nat) :
    ∃ out bodyOut, ∃ body : ProfileFinishBody fast os base ⟨enteredState s.cpu 224#64, s.fpcr⟩ bodyOut inner key,
      FinishScheduledSteps fast os base env tick s.cpu body.trace out.cpu ∧
      (∀ e ∈ body.trace, CallAccess (profileFinishScope fast os base s.cpu extent) (observedAccessEvent e)) ∧
      ProfileFinishResult s out inner key ∧
      (∀ p, (profileFinishScope fast os base s.cpu extent).protected p →
        ¬ (profileFinishWorkspace fast s.cpu).Contains p → ¬ (finishMac s.cpu).Contains p →
          out.cpu.mem.cells p = s.cpu.mem.cells p) ∧
      body.trace.length = 47 + body.innerTrace.length + body.outerTrace.length := by
  let scope := profileFinishScope fast os base s.cpu extent
  let view : State := ⟨s.cpu.setMem (finishRestrictedMemory scope s.cpu.mem), s.fpcr⟩
  obtain ⟨viewCaller, viewPerm⟩ := profile_finish_restricted_caller caller
  obtain ⟨viewOut, viewBodyOut, alt, ⟨path⟩, _, viewResult, _, viewExtent, viewAuthority, _⟩ :=
    profile_finish_serial fast os base view inner key extent authority viewCaller
  obtain ⟨serial, bodyOut, body, _, serialPath, result, frame, _, _, length⟩ :=
    profile_finish_serial fast os base s inner key extent authority caller
  have observes : body.trace = alt.trace :=
    body.same_complete_trace alt ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have owned := finish_scoped_trace viewCaller alt path viewExtent viewAuthority viewResult.live viewPerm
  rw [← observes] at owned
  have code (i : Nat) (hi : i < (program (armSHATarget os fast base)).code.length) :
      scope.protected (armSHATarget os fast base + BitVec.ofNat 64 i) := by
    rw [program_code_length] at hi
    have size : 896 ≤ (finishSHAImage fast (armSHATarget os fast base)).bytes := by cases fast; exact Nat.le_refl 896; exact (show 896 ≤ 960 by decide)
    have hit := caller_region_contains_offset _ caller.imageValid i (hi.trans_le size)
    cases fast <;> exact .inl (.inr (.inr (.inr hit)))
  obtain ⟨actual, scheduled, regs, cells⟩ :=
    serialPath.schedule env owned result.live code tick s.cpu rfl (fun _ _ => rfl)
  exact ⟨⟨actual, serial.fpcr⟩, bodyOut, body, scheduled, owned,
    result.resume caller.macValid (fun p h => Or.inr (show scope.exclusive p from Or.inr h)) regs cells rfl,
    fun p own stack mac => (cells p own).symm.trans (frame p stack mac), length⟩

end Crypto.HMACSHA256.ARM64
