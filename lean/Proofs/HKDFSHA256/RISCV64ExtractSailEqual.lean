import Proofs.HKDFSHA256.RISCV64ExtractSailPlacement
import Proofs.HKDFSHA256.RISCV64ExtractSymbolicEqual
import Proofs.HMACSHA256.RISCV64EntryPlatform
import Proofs.StatelessBaseline

namespace Crypto.HKDFSHA256.RISCV64.hkdf_extract_profile

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256.RISCV64
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid stackRegion_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset memoryBytes32)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def extractSailBorrow (base : Addr) (s : CPU) (sn mn cap : Nat) : BorrowScope where
  shared p := (entrySailBorrow base (extractCallee base s) sn mn cap).shared p ∨ extractText base p
  exclusive p := (entrySailBorrow base (extractCallee base s) sn mn cap).exclusive p ∨ (extractFrame s).Contains p

structure SailInvocation (base : Addr) where
  state : CPU
  machine : Machine
  input : ByteList
  message : ByteList
  keyExtent : Nat
  messageExtent : Nat
  capacity : Nat
  caller : ExtractCall base state input message keyExtent messageExtent capacity
  board : ScalarBoard machine
  original : StateAgrees machine state
  text : ExtractSailText base state
  placement : EntrySailPlacement base
  extractPlacement : RAMWindow (routineAddress base extract) (extract.image.size + 2)
  ram : ∀ p, (extractSailBorrow base state keyExtent messageExtent capacity).protected p →
    0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000

def SailInvocation.scope {base : Addr} (c : SailInvocation base) : BorrowScope :=
  extractSailBorrow base c.state c.keyExtent c.messageExtent c.capacity

def SailInvocation.events {base : Addr} (c : SailInvocation base) (inner : List (List Access)) :=
  extractEntryEvents (routineAddress base extract) (c.state.reg 2#5) ++ inner ++
    extractReturnEvents (routineAddress base extract + 8#64) (extractStack c.state)

structure SailEnvironment (scope : BorrowScope) where
  schedule : MemorySchedule scope.protected
  effect : Nat → CPU → AccessEvent
  allowed : ∀ tick state, EnvironmentAccess scope (effect tick state)

abbrev SailInvocation.Environment {base : Addr} (c : SailInvocation base) := SailEnvironment c.scope

def SailInvocation.Execution {base : Addr} (c : SailInvocation base)
    (env : c.Environment) (tick : Nat) (out : CPU) (machine : Machine) (trace : List (List Access)) : Prop :=
  LinkedSailRun base env.schedule tick c.machine c.state trace machine out ∧
    (∀ event ∈ trace, ∀ a ∈ event, CallAccess c.scope (memoryEvent a)) ∧
    (∃ inner, trace = c.events inner ∧
      EntryTrace base (extractCallee base c.state) c.input c.message c.capacity inner) ∧
    trace.getLast? = some [.fetch (routineAddress base extract + 12#64) 2]

def SailInvocation.Result {base : Addr} (c : SailInvocation base) (out : CPU) (machine : Machine) : Prop :=
  ExtractResult base c.state out c.input c.message c.capacity c.scope.protected ∧
    StateAgrees machine out ∧ SystemRegistersAgree c.machine machine ∧ PreservesPointers c.state out

def serialEnvironment {base : Addr} (c : SailInvocation base) : c.Environment where
  schedule := ⟨fun _ s => s.mem, fun _ _ _ _ => rfl⟩
  effect _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  allowed _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

def SamePublic {base : Addr} (c d : SailInvocation base) : Prop :=
  c.capacity = d.capacity ∧ EntryPublic c.state d.state c.input d.input c.message d.message

def SailReference : Prop :=
  ∀ {base} (c : SailInvocation base),
    ∃ out machine trace, c.Execution (serialEnvironment c) 0 out machine trace ∧
      c.Result out machine ∧ trace.length ≤ entryStepBound c.input.bytes.size c.message.bytes.size c.capacity + 6

def SailConcurrency : Prop :=
  ∀ {base} (c : SailInvocation base) (env : c.Environment) (tick : Nat),
    ∃ out machine trace, c.Execution env tick out machine trace ∧ c.Result out machine

def SailPublicPair : Prop :=
  ∀ {base} (c d : SailInvocation base) (_ : SamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD finalC finalD trace, c.Execution envC tickC outC finalC trace ∧
      d.Execution envD tickD outD finalD trace ∧
      c.Result outC finalC ∧ d.Result outD finalD ∧ outC.pc = outD.pc

def SailCount : Prop :=
  ∀ {base} (c : SailInvocation base),
    ∃ steps : Nat, steps ≤ entryStepBound c.input.bytes.size c.message.bytes.size c.capacity + 6 ∧
      ∀ (d : SailInvocation base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
        ∃ out machine trace, d.Execution env tick out machine trace ∧ trace.length = steps

def SailDisclosure : Prop :=
  ∀ {base} (c : SailInvocation base) (env : c.Environment) (tick : Nat)
    {out machine trace} (_ : c.Execution env tick out machine trace),
    ∀ event ∈ trace, ∀ a ∈ event, CallAccess c.scope (memoryEvent a)

def SailEffects : Prop :=
  ∀ {base} (c : SailInvocation base) (env : c.Environment) (tick : Nat)
    {out machine trace} (_ : c.Execution env tick out machine trace),
    ∀ event ∈ trace, ∀ a ∈ event,
      (∀ s i, ¬DataRace (memoryEvent a) (env.effect i s)) ∧
      (∀ p, ¬(memoryEvent a).releases p ∧ ¬(memoryEvent a).changesProtection p)

def sailRequirements : Stateless.Requirements where
  referenceAndSafety := SailReference
  concurrentExecution := SailConcurrency
  publicControlAndAddresses := SailPublicPair
  permittedDisclosures := SailDisclosure
  instructionTiming := SailPublicPair ∧ SailCount
  leafAndEffects := SailEffects

private theorem fetch_local {base : Addr} {site n : Nat} (fits : site + n ≤ extract.image.size)
    (j : Nat) (hj : j < n) : extractText base
      (routineAddress base extract + BitVec.ofNat 64 site + BitVec.ofNat 64 j) := by
  exact ⟨site + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩

private theorem local_fetches {base : Addr} {s : CPU} {event : List Access}
    (sample : event ∈ extractEntryEvents (routineAddress base extract) (s.reg 2#5) ∨
      event ∈ extractReturnEvents (routineAddress base extract + 8#64) (extractStack s))
    (p : Addr) (n : Nat) (atFetch : .fetch p n ∈ event) (j : Nat) (hj : j < n) :
    extractText base (p + BitVec.ofNat 64 j) := by
  rcases sample with before | after
  · simp only [extractEntryEvents, List.mem_cons, List.not_mem_nil, or_false] at before
    rcases before with rfl | rfl | rfl
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Access.fetch.injEq,
      reduceCtorEq] at atFetch
    · rcases atFetch with ⟨rfl, rfl⟩
      simpa using fetch_local (base := base) (site := 0) (n := 2) (by decide) j hj
    · rcases atFetch with ⟨rfl, rfl⟩
      exact fetch_local (site := 2) (n := 2) (by decide) j hj
    · rcases atFetch with ⟨rfl, rfl⟩
      exact fetch_local (site := 4) (n := 4) (by decide) j hj
  · simp only [extractReturnEvents, List.mem_cons, List.not_mem_nil, or_false] at after
    rcases after with rfl | rfl | rfl
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Access.fetch.injEq,
      reduceCtorEq] at atFetch
    · rcases atFetch with ⟨rfl, rfl⟩
      exact fetch_local (site := 8) (n := 2) (by decide) j hj
    · rcases atFetch with ⟨rfl, rfl⟩
      rw [show routineAddress base extract + 8#64 + 2#64 = routineAddress base extract + 10#64 by rw [BitVec.add_assoc]; rfl]
      exact fetch_local (site := 10) (n := 2) (by decide) j hj
    · rcases atFetch with ⟨rfl, rfl⟩
      rw [show routineAddress base extract + 8#64 + 4#64 = routineAddress base extract + 12#64 by rw [BitVec.add_assoc]; rfl]
      exact fetch_local (site := 12) (n := 2) (by decide) j hj

private theorem owned_local {base : Addr} (c : SailInvocation base) {e : List Access}
    (localStep : e ∈ extractEntryEvents (routineAddress base extract) (c.state.reg 2#5) ∨
      e ∈ extractReturnEvents (routineAddress base extract + 8#64) (extractStack c.state))
    (a : Access) (present : a ∈ e) : CallAccess c.scope (memoryEvent a) := by
  have frameValid : (extractFrame c.state).Valid := stackRegion_valid _ _
    (Nat.le_trans (by decide : 16 ≤ 912) c.caller.stackAvailable)
  have atFrame (j : Nat) (hj : j < 8) :=
    caller_region_contains_offset (extractFrame c.state) frameValid j (by change j < 16; omega)
  cases a with
  | fetch p n =>
    exact ⟨fun _ ⟨j, hj, eq⟩ => eq ▸ .inl (.inr (local_fetches localStep p n present j hj)),
      fun _ => False.elim, fun _ => id, fun _ => id⟩
  | read p w =>
    have shape : p = extractStack c.state ∧ w = .double := by
      rcases localStep with pre | post
      · simp only [extractEntryEvents, List.mem_cons, List.not_mem_nil, or_false] at pre
        rcases pre with rfl | rfl | rfl <;> simp at present
      · simp only [extractReturnEvents, List.mem_cons, List.not_mem_nil, or_false] at post
        rcases post with rfl | rfl | rfl <;> simpa using present
    rcases shape with ⟨rfl, rfl⟩
    exact ⟨fun _ ⟨j, hj, eq⟩ => eq ▸ .inr (.inr (atFrame j hj)),
      fun _ => False.elim, fun _ => id, fun _ => id⟩
  | write p w =>
    have shape : p = extractStack c.state ∧ w = .double := by
      rcases localStep with pre | post
      · simp only [extractEntryEvents, List.mem_cons, List.not_mem_nil, or_false] at pre
        rcases pre with rfl | rfl | rfl <;> simpa [extractStack] using present
      · simp only [extractReturnEvents, List.mem_cons, List.not_mem_nil, or_false] at post
        rcases post with rfl | rfl | rfl <;> simp at present
    rcases shape with ⟨rfl, rfl⟩
    exact ⟨fun _ => False.elim, fun _ ⟨j, hj, eq⟩ => eq ▸ .inr (atFrame j hj), fun _ => id, fun _ => id⟩

private theorem real_run {base : Addr} (c : SailInvocation base) (env : c.Environment) (tick : Nat) :
    ∃ out machine inner, c.Execution env tick out machine (c.events inner) ∧ c.Result out machine ∧
      EntryTrace base (extractCallee base c.state) c.input c.message c.capacity inner ∧
      (c.events inner).length ≤ entryStepBound c.input.bytes.size c.message.bytes.size c.capacity + 6 := by
  let s := c.state
  let entering := extractCallee base s
  obtain ⟨serial, middle, inner, ran, value, shape, stack, link, bound, pointers⟩ := extract_serial_with_pointers c.caller
  change ProgramExecution base s
    (runOpsEvents extractEntryCode s ++ inner ++ runOpsEvents extractReturnCode middle) serial at ran
  rw [Crypto.HKDFSHA256.RISCV64.entry_events, Crypto.HKDFSHA256.RISCV64.return_events, c.caller.pc, stack, link] at ran
  have widen {p : Addr} (here : (entryBorrow base entering c.keyExtent c.messageExtent c.capacity).protected p) :
      c.scope.protected p :=
    here.elim (fun b => .inl (.inl (.inl b))) (fun b => .inr (.inl b))
  have owned (event : List Access) (seen : event ∈ c.events inner) (a : Access) (present : a ∈ event) :
      CallAccess c.scope (memoryEvent a) := by
    simp only [SailInvocation.events, List.mem_append] at seen
    rcases seen with (pre | call) | post
    · exact owned_local c (.inl pre) a present
    · have h := entry_trace_owned c.caller.callee shape event call a present
      exact ⟨fun p r => widen (h.1 p r), fun p r => .inl (h.2.1 p r), h.2.2⟩
    · exact owned_local c (.inr post) a present
  have fetches (event : List Access) (seen : event ∈ c.events inner) (p : Addr) (n : Nat)
      (present : Access.fetch p n ∈ event) (j : Nat) (hj : j < n) :
      linkedCode base (p + BitVec.ofNat 64 j) ∨ extractText base (p + BitVec.ofNat 64 j) := by
    simp only [SailInvocation.events, List.mem_append] at seen
    rcases seen with (pre | call) | post
    · exact .inr (local_fetches (.inl pre) p n present j hj)
    · exact .inl (entry_linked_fetches c.caller.callee shape event call p n present j hj)
    · exact .inr (local_fetches (.inr post) p n present j hj)
  have ran' : ProgramExecution base s (c.events inner) serial := ran
  obtain ⟨out, scheduled, same⟩ := ran'.scheduled env.schedule tick (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (owned e he a ha))
    (fun j hj => widen (entry_sha_borrowed c.caller.callee j hj))
  have placed := scheduled.extract_placed c.board c.text c.placement c.extractPlacement
    (fun _ h => .inl (.inl (.inl (.inl (.inl h)))))
    (fun _ h => .inl (.inl (.inr h))) (fun _ h => .inl (.inr h)) c.ram owned fetches
  obtain ⟨machine, actual, view, system⟩ := placed.observed c.board (fun _ _ => rfl) c.original
  have reg (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, ← same.registers]
  refine ⟨out, machine, inner, ⟨actual, owned, ⟨inner, rfl, shape⟩, ?_⟩,
    ⟨⟨(reg _).trans value.status, (reg _).trans value.sp, same.pc.symm.trans value.link,
      fun i => (reg _).trans (value.saved i), ?_, ?_, ?_, ?_⟩, view, system,
      fun r h => (reg r).trans (pointers r h)⟩, shape, ?_⟩
  · simp only [SailInvocation.events, List.getLast?_append, extractReturnEvents, Option.some_or,
      List.getLast?_cons_cons, List.getLast?_singleton, BitVec.add_assoc]
    rfl
  · intro short p held offFrame offNested
    exact (same.memory p held).symm.trans (value.smallFrame short p trivial offFrame offNested)
  · intro enough
    rw [← value.mac enough]
    apply Vector.ext
    intro i hi
    simp only [memoryBytes32, Vector.getElem_ofFn]
    apply read8_same
    have hit := caller_region_contains_offset (entryMac entering) c.caller.callee.resources.macValid i hi
    rw [show (entryMac entering).base = s.reg 13#5 from extractCallee_reg base s 13#5
      (by decide) (by decide) (by decide)] at hit
    exact (same.memory _ (.inr (.inl (.inr (.inr hit))))).symm
  · intro enough
    have fits : 8 + (c.capacity - 8) ≤ c.capacity := by have := c.caller.callee.capacityMin; omega
    have aligned : entryScratch entering c.capacity = entryScratch s c.capacity := by
      unfold entryScratch
      rw [show entering.reg 12#5 = s.reg 12#5 from extractCallee_reg base s 12#5
        (by decide) (by decide) (by decide)]
    have valid : (entryScratch s c.capacity).Valid := aligned ▸ c.caller.callee.resources.scratchValid
    apply (value.scratch enough).preserved (hmacInner_layout _ _ _ enough) (extent := c.capacity - 8)
      (by rfl) (regionSlice_valid _ _ _ valid fits)
    intro p hit
    have member := regionSlice_inside (entryScratch s c.capacity) 8 (c.capacity - 8) valid fits p hit
    exact (same.memory p (.inr (.inl (.inr (.inl (aligned.symm ▸ member)))))).symm
  · intro enough p held offFrame offStack offScratch offMac
    exact (same.memory p held).symm.trans (value.frame enough p trivial offFrame offStack offScratch offMac)
  · simp [SailInvocation.events, extractEntryEvents, extractReturnEvents]
    omega

private theorem matching_trace {base : Addr} {c d : SailInvocation base} {traceC traceD : List (List Access)}
    (same : SamePublic c d)
    (l : EntryTrace base (extractCallee base c.state) c.input c.message c.capacity traceC)
    (r : EntryTrace base (extractCallee base d.state) d.input d.message d.capacity traceD) :
    c.events traceC = d.events traceD := by
  have equal := entry_same_trace l (same.1.symm ▸ r) (callee_public base same.2)
  simp only [SailInvocation.events, extractStack, same.2.sp, equal]

private theorem public_pair : SailPublicPair := by
  intro base c d same envC envD tickC tickD
  obtain ⟨outC, finalC, traceC, left, resultC, shapeC, _⟩ := real_run c envC tickC
  obtain ⟨outD, finalD, traceD, right, resultD, shapeD, _⟩ := real_run d envD tickD
  have equal := matching_trace same shapeC shapeD
  exact ⟨outC, outD, finalC, finalD, c.events traceC, left, equal.symm ▸ right, resultC, resultD,
    resultC.1.link.trans (same.2.link.trans resultD.1.link.symm)⟩

private theorem full_reference : SailReference := by
  intro base c
  obtain ⟨out, machine, inner, ran, result, _, bound⟩ := real_run c (serialEnvironment c) 0
  exact ⟨out, machine, c.events inner, ran, result, bound⟩

theorem sail_equal : Stateless.Equal sailRequirements where
  referenceAndSafety := full_reference
  concurrentExecution := by
    intro base c env tick
    obtain ⟨out, machine, trace, run, result, _, _⟩ := real_run c env tick
    exact ⟨out, machine, c.events trace, run, result⟩
  publicControlAndAddresses := public_pair
  permittedDisclosures := by
    intro base c env tick out machine trace run event member a present
    exact run.2.1 event member a present
  instructionTiming := by
    refine ⟨public_pair, ?_⟩
    intro base c
    obtain ⟨_, _, trace, _, _, shape, bound⟩ := real_run c (serialEnvironment c) 0
    refine ⟨(c.events trace).length, bound, ?_⟩
    intro d same env tick
    obtain ⟨out, machine, otherTrace, run, _, otherShape, _⟩ := real_run d env tick
    exact ⟨out, machine, d.events otherTrace, run, congrArg List.length (matching_trace same shape otherShape).symm⟩
  leafAndEffects := by
    intro base c env tick out machine trace run event member a present
    have owned := run.2.1 event member a present
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.allowed i s),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

end Crypto.HKDFSHA256.RISCV64.hkdf_extract_profile
