import Proofs.Keccak256.X86Memory
import Proofs.Keccak256.X86PublicCall
import Proofs.Keccak256.X86RetireCall
import Proofs.HMACSHA256.BorrowedNative
import Reference.Keccak256

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess DataByte byteView byteView_read platformState savedReg)
open Crypto.ARM64.Imported (DataAccess caller_outside_delta caller_region_contains_offset memoryBytes32)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses localAccesses)

def roundBody : List Instr := roundCode.getD []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem round_decoded : roundCode = some roundBody := by
  have existsRound : roundCode.isSome = true := by decide +kernel
  cases known : roundCode with
  | none => simp [known] at existsRound
  | some code => simp only [roundBody, known, Option.getD_some]

structure Invocation (base : Val) where
  cpu : Cpu
  message : Crypto.Reference.ByteList
  extent : Nat
  authority : Authority
  caller : MemoryEntry base cpu message extent authority

def Invocation.memory {base : Val} (call : Invocation base) : CallMemory :=
  callMemory base call.cpu call.extent

def Invocation.rights {base : Val} (call : Invocation base) : Authority :=
  logicalAuthority base call.memory call.message

def Invocation.code {base : Val} (call : Invocation base) : List Instr :=
  callCode roundBody call.message.bytes

def Invocation.bound {base : Val} (call : Invocation base) : Nat :=
  call.code.length

/-- The local proof uses only authority granted by the original caller. -/
theorem Invocation.promote {base : Val} (c : Invocation base) {s : Cpu} {i : Instr}
    {accesses : List DataAccess} (localRights : PermittedAccesses c.rights s i accesses) :
    PermittedAccesses c.authority s i accesses := by
  refine ⟨?_, ?_⟩
  · intro p fetched
    exact ⟨(localRights.1 p fetched).1, c.caller.executable p (localRights.1 p fetched).2⟩
  · intro a member p byte
    have granted := localRights.2 a member p byte
    refine ⟨granted.1, ?_⟩
    cases writes : a.write
    · simp only [writes, Bool.false_eq_true, if_false] at granted ⊢
      rcases granted.2 with header | payload | frame | image
      · exact c.caller.memory.inputRead p (c.caller.memory.header_inside header)
      · exact c.caller.memory.inputRead p (c.caller.memory.payload_inside payload)
      · exact c.caller.memory.frameRead p frame
      · exact c.caller.memory.imageRead p image
    · simp only [writes, if_true] at granted ⊢
      exact granted.2.elim (c.caller.memory.digestWrite p) (c.caller.memory.frameWrite p)

def DataFootprint {base : Val} (c : Invocation base) (events : List Event) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e.2.2, ∀ p, DataByte a p →
    if a.write then c.memory.scope.exclusive p else c.memory.reads c.message p

theorem ScheduledExecution.dataFootprint {base : Val} (c : Invocation base)
    {env : Environment c.memory.scope} {tick s out events}
    (run : ScheduledExecution base c.rights env tick s events out) :
    DataFootprint c events := by
  induction run with
  | nil => simp [DataFootprint]
  | step live known fetched observe granted safe tail ih =>
    intro e seen a member p byte
    rcases List.mem_cons.mp seen with rfl | later
    · exact (granted.2 a member p byte).2
    · exact ih e later a member p byte

theorem ScheduledExecution.callerAuthority {base : Val} (c : Invocation base)
    {env : Environment c.memory.scope} {tick s out events}
    (run : ScheduledExecution base c.rights env tick s events out) :
    ScheduledExecution base c.authority env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step live known fetched observe granted safe _ ih =>
    exact .step live known fetched observe (c.promote granted) safe ih

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = BitVec.ofNat 64 (Crypto.Reference.keccak256 call.message).1
  returns : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  running : out.ms = none
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  platform : platformState out = platformState call.cpu
  digest : memoryBytes32 (byteView out.mem) (call.cpu.regs.get .rsi) =
    (Crypto.Reference.keccak256 call.message).2.map UInt8.toBitVec
  preservesBorrowed : ∀ p, call.memory.scope.protected p →
    ¬call.memory.frame.Contains p → ¬call.memory.digest.Contains p → out.mem.read p = call.cpu.mem.read p

theorem ScheduledExecution.platform {base : Val} {authority : Authority} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : ScheduledExecution base authority env tick s events out) (df : s.flags.df = false) :
    platformState out = platformState s := by
  induction run with
  | nil => rfl
  | @step tick cpu out i events accesses live known fetch obs permissions race tail ih =>
    have localFrame := modeled_platform i {cpu with mem := env.memory tick cpu} known live df
    have direction : (X86.step i {cpu with mem := env.memory tick cpu}).flags.df = false :=
      (congrArg (fun p => p.2.2.2.2.2) localFrame).trans df
    exact (ih direction).trans localFrame

structure TimingProfile where
  cost : Instr → Cpu → Nat
  observedCost : Event → Nat
  law : ∀ i cpu accesses, locallyModeled i = true → localAccesses cpu i = some accesses →
    cost i cpu = observedCost (cpu.rip, i, accesses)

def TimingProfile.traceCost (profile : TimingProfile) (events : List Event) : Nat :=
  (events.map profile.observedCost).sum

inductive CostedExecution (base : Val) (authority : Authority) (profile : TimingProfile)
    {scope : BorrowScope} (env : Environment scope) : Nat → Cpu → List Event → Cpu → Nat → Prop where
  | nil (tick : Nat) (cpu : Cpu) : CostedExecution base authority profile env tick cpu [] cpu 0
  | step {tick : Nat} {cpu out : Cpu} {i : Instr} {events : List Event} {cost : Nat}
      {accesses : List DataAccess}
      (live : cpu.ms = none) (known : locallyModeled i = true)
      (fetched : fetch base {cpu with mem := env.memory tick cpu} = some i)
      (observe : localAccesses cpu i = some accesses)
      (permitted : PermittedAccesses authority cpu i accesses)
      (raceFree : ¬DataRace (ReportedAccess cpu.rip i accesses) (env.event tick cpu))
      (tail : CostedExecution base authority profile env (tick + 1)
        (X86.step i {cpu with mem := env.memory tick cpu}) events out cost) :
      CostedExecution base authority profile env tick cpu ((cpu.rip, i, accesses) :: events) out
        (profile.cost i cpu + cost)

theorem ScheduledExecution.costed {base : Val} {authority : Authority} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : ScheduledExecution base authority env tick s events out) (profile : TimingProfile) :
    CostedExecution base authority profile env tick s events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | step live known fetched observe permitted race _ ih =>
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← profile.law _ _ _ known observe]
    exact .step live known fetched observe permitted race ih

theorem CostedExecution.erase {base : Val} {authority : Authority} {profile : TimingProfile} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s out : Cpu} {events : List Event} {cost : Nat}
    (run : CostedExecution base authority profile env tick s events out cost) :
    ScheduledExecution base authority env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step live known fetched observe permitted race _ ih => exact .step live known fetched observe permitted race ih

private def instructionUnits : TimingProfile := ⟨fun _ _ => 1, fun _ => 1, fun _ _ _ _ _ => rfl⟩

private theorem trace_length (code : List Instr) (s : Cpu) : (observations code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [observations, List.length_cons, ih]

private theorem result_of_agreement {base : Val} (call : Invocation base) (serial : Cpu) (final : Mem)
    (kept : KeepsBorrowed call.memory.scope serial.mem.read final.read)
    (status : serial.regs.get .rax = 0#64) (stack : serial.regs.get .rsp = call.cpu.regs.get .rsp + 8#64)
    (link : serial.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)) (live : serial.ms = none)
    (saved : ∀ i : Fin 6, serial.regs.get (savedReg i) = call.cpu.regs.get (savedReg i))
    (platform : platformState serial = platformState call.cpu)
    (digest : memoryBytes32 (byteView serial.mem) (call.cpu.regs.get .rsi) =
      (Crypto.Reference.keccak256 call.message).2.map UInt8.toBitVec)
    (outside : ∀ p, 488 ≤ (p - frameBase call.cpu).toNat → 32 ≤ (p - call.cpu.regs.get .rsi).toNat →
      serial.mem.read p = call.cpu.mem.read p) :
    Result call {serial with mem := final} := by
  refine ⟨status, link, live, stack, saved, platform, ?_, ?_⟩
  · rw [← digest]
    apply Vector.ext
    intro i within
    have point := caller_region_contains_offset call.memory.digest call.caller.memory.digestValid i within
    simp only [memoryBytes32, Vector.getElem_ofFn, byteView_read]
    exact kept _ (.inr (.inl point))
  · intro p borrowed notFrame notOutput
    have offStack := caller_outside_delta call.memory.frame call.caller.memory.frameValid p notFrame
    have offDigest := caller_outside_delta call.memory.digest call.caller.memory.digestValid p notOutput
    exact (kept p borrowed).trans (outside p (Nat.le_trans (by decide : 488 ≤ 496) offStack) offDigest)

private theorem platform_memory (cpu : Cpu) (mem : Mem) :
    platformState {cpu with mem := mem} = platformState cpu := rfl

attribute [local irreducible] runRoundCode DataGranted roundBody

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem call_under_schedule {base : Val} (call : Invocation base) (env : Environment call.memory.scope) :
    ∃ out events, ScheduledExecution base call.rights env 0 call.cpu events out ∧
      events.length ≤ call.bound ∧ Result call out ∧
      (∀ e ∈ events, CallAccess call.memory.scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      events = observations call.code call.cpu := by
  let serial := runRoundCode call.code call.cpu
  have raw : CallEntry base call.cpu call.message := logical_call_entry call.caller
  have apart := digest_apart call.caller
  have codeGrants : ImageGrants call.rights base := image_grants call.caller
  have dataGrants : DataGranted call.rights call.code call.cpu := logical_grants call.caller round_decoded
  obtain ⟨events, native, _, status, stack, link, live, _, saved, digest, exterior⟩ :=
    native_call_from_grants (base := base) (code := roundBody) round_decoded call.cpu call.message raw
      apart call.caller.link call.caller.code (authority := call.rights) codeGrants dataGrants
  obtain ⟨_, _, _, _, _, _, _, _, decodedPath⟩ :=
    decoded_call_matches (base := base) (code := roundBody) round_decoded call.cpu call.message raw apart call.caller.link
  have run : Execution base call.rights call.cpu call.code events serial := native
  have path : AddressPath base call.cpu call.code := decodedPath
  have borrowed : ∀ e ∈ events, CallAccess call.memory.scope (ReportedAccess e.1 e.2.1 e.2.2) :=
    run.borrowed_accesses (logical_scoped call.caller)
  have replay := AddressPath.schedule (base := base) (authority := call.rights) (s := call.cpu)
    (code := call.code) (events := events) path run call.caller.direction env borrowed 0 call.cpu.mem (fun _ _ => rfl)
  obtain ⟨mem, scheduled, kept⟩ := replay
  have initialDf : ({call.cpu with mem := call.cpu.mem} : Cpu).flags.df = false := call.caller.direction
  have nextFrame : platformState {serial with mem := mem} =
      platformState {call.cpu with mem := call.cpu.mem} :=
    ScheduledExecution.platform (s := {call.cpu with mem := call.cpu.mem})
      (out := {serial with mem := mem}) scheduled initialDf
  have frame : platformState serial = platformState call.cpu := by
    simpa only [platform_memory] using nextFrame
  have thisCode : callCode roundBody call.message.bytes = call.code := rfl
  simp only [thisCode] at status stack link live saved digest exterior
  have result : Result call {serial with mem := mem} :=
    result_of_agreement call serial mem kept status stack link live saved frame digest exterior
  have traceEq : events = observations call.code call.cpu := run.observations_eq
  have bound : events.length ≤ call.bound := by
    rw [traceEq, trace_length]
    exact Nat.le_refl _
  exact ⟨{serial with mem := mem}, events, scheduled, bound, result, borrowed, traceEq⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := fun c => Environment c.memory.scope
  Profile := fun _ => TimingProfile
  scope := fun c => c.memory.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := Invocation.bound
  scheduled := fun {base} c env events out =>
    ScheduledExecution base c.authority env 0 c.cpu events out ∧ DataFootprint c events
  costed := fun {base} c env profile events out cost =>
    CostedExecution base c.authority profile env 0 c.cpu events out cost ∧ DataFootprint c events
  samePublic a b := SamePublicCall a.cpu b.cpu a.message b.message

namespace keccak256

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, events, run, bound, result, allowed, _⟩ := call_under_schedule call env
    exact ⟨out, events, ⟨run.callerAuthority call, run.dataFootprint call⟩, bound, result, fun e hit a seen => (List.mem_singleton.mp seen).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, runA, _, _, _, traceA⟩ := call_under_schedule a envA
    obtain ⟨outB, eventsB, runB, _, _, _, traceB⟩ := call_under_schedule b envB
    have publicInputs := call_public round_decoded a.cpu b.cpu a.message b.message (logical_call_entry a.caller)
      (logical_call_entry b.caller) same (digest_apart a.caller) (digest_apart b.caller) a.caller.link b.caller.link
    have observations := traceA.trans (publicInputs.trans traceB.symm)
    rw [← observations] at runB
    exact ⟨outA, outB, eventsA, profile.traceCost eventsA,
      ⟨(runA.callerAuthority a).costed profile, runA.dataFootprint a⟩,
      ⟨(runB.callerAuthority b).costed profile, runB.dataFootprint b⟩⟩
  · intro base call env profile events out cost run
    exact ⟨run.1.erase, run.2⟩

end keccak256
end Crypto.Keccak256.X86_64
