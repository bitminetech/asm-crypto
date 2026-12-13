import Proofs.HMACSHA256.ARM64EntryProfileSchedule
import Proofs.StatelessBaseline

namespace Crypto.HMACSHA256.ARM64.hmac_sha256

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.ARM64.CallFrame (State)
open KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

structure Invocation (fast : Bool) (os : System) (base : Addr) where
  state : State
  input : ByteList
  message : ByteList
  keyExtent : Nat
  messageExtent : Nat
  capacity : Nat
  authority : Authority
  caller : ProfileEntryCaller fast os base state.cpu input message keyExtent messageExtent capacity authority

abbrev Invocation.Scope {fast os base} (c : Invocation fast os base) :=
  profileEntryScope fast os base c.state.cpu c.keyExtent c.messageExtent c.capacity

abbrev Invocation.Environment {fast os base} (c : Invocation fast os base) :=
  BorrowEnvironment c.Scope (fun _ => True)

def Invocation.Execution {fast os base} (c : Invocation fast os base) (env : c.Environment)
    (tick : Nat) (out : State) (trace : List InstructionObservation) : Prop :=
  EntryScheduled fast os base env tick c.state.cpu trace out.cpu ∧
    (∀ e ∈ trace, CallAccess c.Scope (observedAccessEvent e)) ∧
    trace.getLast? = (entryReturnEvents base c.state.cpu).getLast?

structure Invocation.Result {fast os base} (c : Invocation fast os base) (out : State) : Prop where
  status : out.cpu.readReg64 .x0 = BitVec.ofNat 64 (hmacSha256 c.input c.message c.capacity).status
  stack : out.cpu.sp = c.state.cpu.sp
  link : out.cpu.pc = c.state.cpu.readReg64 .lr
  live : out.cpu.status = .Running
  saved : ∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = c.state.cpu.readReg64 (savedRegister i.val)
  platform : FinishPlatform c.state.cpu out.cpu
  fpcr : out.fpcr = c.state.fpcr
  smallFrame : c.capacity < hmacScratchRequired c.message →
    ∀ p, c.Scope.protected p → ¬ (entrySaved c.state.cpu).Contains p → out.cpu.mem.cells p = c.state.cpu.mem.cells p
  mac : hmacScratchRequired c.message ≤ c.capacity →
    memoryBytes32 out.cpu.mem (c.state.cpu.readReg64 .x3) =
      (EthLib.Cryptography.Hash.Hmac.hmac32 c.input.bytes c.message.bytes).map UInt8.toBitVec
  scratch : hmacScratchRequired c.message ≤ c.capacity →
    EncodedByteList out.cpu.mem (c.state.cpu.readReg64 .x2 + 8#64)
      (hmacInner c.message (hmacKey c.input) c.capacity)
  frame : ∀ p, c.Scope.protected p → ¬ (profileEntryFrame fast c.state.cpu).Contains p →
    ¬ (⟨c.state.cpu.readReg64 .x2 + 8#64, 88 + c.message.bytes.size⟩ : Region).Contains p →
    ¬ (entryMac c.state.cpu).Contains p → out.cpu.mem.cells p = c.state.cpu.mem.cells p

def SamePublic {fast os base} (c d : Invocation fast os base) : Prop :=
  c.capacity = d.capacity ∧ EntryPublic c.state.cpu d.state.cpu c.input d.input c.message d.message

def Reference (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base),
    (∃ out trace, c.Execution (entryIdentity c.Scope) 0 out trace ∧ c.Result out) ∧
    ∃ out trace, ProfileEntrySerial fast os base c.state c.input c.message c.keyExtent c.capacity
      c.authority c.Scope trace out ∧ ProfileEntryResult fast c.state.cpu out.cpu c.input c.message c.capacity ∧
      out.fpcr = c.state.fpcr

def Concurrency (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat),
    ∃ out trace, c.Execution env tick out trace ∧ c.Result out

def PublicPair (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c d : Invocation fast os base) (_ : SamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace ∧
      c.Result outC ∧ d.Result outD ∧ outC.cpu.pc = outD.cpu.pc

def Count (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base), ∃ bound : Nat,
    ∀ (d : Invocation fast os base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = bound

def Disclosure (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) {out trace}
      (_ : c.Execution env tick out trace),
    ∀ e ∈ trace, CallAccess c.Scope (observedAccessEvent e)

def Effects (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) {out trace}
      (_ : c.Execution env tick out trace), ∀ e ∈ trace,
    (∀ s i, ¬ DataRace (observedAccessEvent e) (env.event i s)) ∧
    (∀ p, ¬ (observedAccessEvent e).releases p ∧ ¬ (observedAccessEvent e).changesProtection p)

def requirements (fast : Bool) (os : System) : Stateless.Requirements where
  referenceAndSafety := Reference fast os
  concurrentExecution := Concurrency fast os
  publicControlAndAddresses := PublicPair fast os
  permittedDisclosures := Disclosure fast os
  instructionTiming := PublicPair fast os ∧ Count fast os
  leafAndEffects := Effects fast os

private theorem result_resumes {fast os base} (c : Invocation fast os base) (serial out : State)
    (result : ProfileEntryResult fast c.state.cpu serial.cpu c.input c.message c.capacity)
    (regs : CPUProjection serial.cpu = CPUProjection out.cpu)
    (memory : SameCellsOn c.Scope.protected serial.cpu.mem out.cpu.mem) (control : out.fpcr = c.state.fpcr) :
    c.Result out := by
  refine ⟨(congrArg (·.readReg64 .x0) regs).symm.trans result.status,
    (congrArg Arm64.State.sp regs).symm.trans result.sp, (congrArg Arm64.State.pc regs).symm.trans result.link,
    (congrArg Arm64.State.status regs).symm.trans result.live,
    fun i => (congrArg (·.readReg64 (savedRegister i.val)) regs).symm.trans (result.saved i),
    ⟨(congrArg (·.readReg64 (.gpr 18#5)) regs).symm.trans result.platform.x18,
      fun r lo hi => (congrArg (·.readVReg128 r) regs).symm.trans (result.platform.vectors r lo hi),
      (congrArg Arm64.State.fpsr regs).symm.trans result.platform.fpsr,
      (congrArg Arm64.State.tpidrEl0 regs).symm.trans result.platform.tls⟩,
    control, fun small p hp off => (memory p hp).symm.trans (result.smallFrame small p off), ?_, ?_,
    fun p hp stack scratch mac => (memory p hp).symm.trans (result.frame p stack scratch mac)⟩
  · intro room
    rw [← result.mac room]
    apply Vector.ext
    intro i hi
    simp only [memoryBytes32, Vector.getElem_ofFn]
    have hit := caller_region_contains_offset (entryMac c.state.cpu) c.caller.macValid i hi
    exact read8_of_cell _ (memory _ (.inr (.inr (.inr hit)))).symm
  · intro room
    have fits : 8 + (c.capacity - 8) ≤ c.capacity := by have := c.caller.capacityMin; omega
    apply (result.scratch room).preserved (hmacInner_layout _ _ _ room) (extent := c.capacity - 8)
      (by rfl) (regionSlice_valid _ 8 _ c.caller.scratchValid fits)
    intro p hit
    exact (memory p (.inr (.inr (.inl (regionSlice_inside _ 8 _ c.caller.scratchValid fits p hit))))).symm

private theorem last_return {fast os base s k m extent capacity authority scope trace out}
    (path : ProfileEntrySerial fast os base s k m extent capacity authority scope trace out) :
    trace.getLast? = (entryReturnEvents base s.cpu).getLast? := by
  cases path <;> simp only [List.getLast?_append, entryReturnEvents, Option.some_or,
    frameReturnEvents, List.getLast?_cons_cons, List.getLast?_singleton]

private theorem observed_run {fast os base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) :
    ∃ serial out trace, c.Execution env tick out trace ∧ c.Result out ∧
      ProfileEntrySerial fast os base c.state c.input c.message c.keyExtent c.capacity c.authority c.Scope trace serial := by
  obtain ⟨serial, actual, trace, path, result, control, scheduled, owned, regs, memory⟩ :=
    profile_entry_scheduled c.caller env tick
  exact ⟨serial, ⟨actual, serial.fpcr⟩, trace, ⟨scheduled, owned, last_return path⟩,
    result_resumes c serial ⟨actual, serial.fpcr⟩ result regs memory control, path⟩

private theorem concurrent (fast : Bool) (os : System) : Concurrency fast os := by
  intro base c env tick
  obtain ⟨_, out, trace, run, result, _⟩ := observed_run c env tick
  exact ⟨out, trace, run, result⟩

private theorem pair (fast : Bool) (os : System) : PublicPair fast os := by
  intro base c d same envC envD tickC tickD
  obtain ⟨_, outC, traceC, left, resultC, pathC⟩ := observed_run c envC tickC
  obtain ⟨_, outD, traceD, right, resultD, pathD⟩ := observed_run d envD tickD
  have traceEq := pathC.same_trace (same.1.symm ▸ pathD) same.2
  exact ⟨outC, outD, traceC, left, traceEq.symm ▸ right, resultC, resultD,
    resultC.link.trans (same.2.link.trans resultD.link.symm)⟩

theorem equal (fast : Bool) (os : System) : Stateless.Equal (requirements fast os) where
  referenceAndSafety := by
    intro base c
    exact ⟨concurrent fast os c (entryIdentity c.Scope) 0,
      profile_entry_serial fast os base c.state c.input c.message c.keyExtent c.messageExtent c.capacity c.authority c.caller⟩
  concurrentExecution := concurrent fast os
  publicControlAndAddresses := pair fast os
  permittedDisclosures := by intro base c env tick out trace run; exact run.2.1
  instructionTiming := by
    refine ⟨pair fast os, ?_⟩
    intro base c
    obtain ⟨_, _, trace, _, _, path⟩ := observed_run c (entryIdentity c.Scope) 0
    refine ⟨trace.length, ?_⟩
    intro d same env tick
    obtain ⟨_, out, other, run, _, path'⟩ := observed_run d env tick
    exact ⟨out, other, run, congrArg List.length (path.same_trace (same.1.symm ▸ path') same.2).symm⟩
  leafAndEffects := by
    intro base c env tick out trace run e member
    have owned := run.2.1 e member
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.accesses i s trivial),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

theorem framed {fast os base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.fpcr = c.state.fpcr ∧
      FinishPlatform c.state.cpu out.cpu ∧ c.Result out := by
  obtain ⟨out, trace, run, result⟩ := concurrent fast os c env tick
  exact ⟨out, trace, run, result.fpcr, result.platform, result⟩

end Crypto.HMACSHA256.ARM64.hmac_sha256
