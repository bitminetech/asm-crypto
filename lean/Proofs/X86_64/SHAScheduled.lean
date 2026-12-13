import Proofs.X86_64.SHAPlatform
import Proofs.X86_64.SHAMemoryLocality
import Proofs.X86_64.SHANativeFootprint

namespace Crypto.X86_64.SHA

open X86

structure Environment (P : Val → Prop) where
  memory : Nat → Cpu → Mem
  protects : ∀ tick s, MemoryAgrees P s.mem (memory tick s)

def runScheduled (base : Val) {P : Val → Prop} (env : Environment P) :
    Nat → Nat → Cpu → Option (Cpu × List Event)
  | 0, _, _ => none
  | fuel+1, tick, s => do
    let current := {s with mem := env.memory tick s}
    let i ← fetch base current
    let after ← stepLoaded base current
    let accesses ← accessTrace i current
    let event := Event.of i current after accesses
    if i.op = .ret then return (after, [event])
    let (out, events) ← runScheduled base env fuel (tick+1) after
    return (out, event :: events)

def TraceReads (P : Val → Prop) (events : List Event) : Prop :=
  ∀ e ∈ events, ∀ p, ObservedByte e.observation.accesses false p → P p

private theorem fetch_same (P : Val → Prop) (base : Val) (s : Cpu) (m : Mem)
    (same : MemoryAgrees P s.mem m)
    (code : ∀ j < functionBytes, P (base + BitVec.ofNat 64 j)) :
    fetch base {s with mem := m} = fetch base s := by
  let fetchAt (off : Nat) (mem : Mem) : Option Instr := do
    guard (off < functionBytes)
    let i ← decodeAt image off
    guard (off + i.len ≤ functionBytes)
    guard ((List.range i.len).all fun j => mem.read (s.rip + BitVec.ofNat 64 j) == image[off + j]!.toBitVec)
    return i
  let off := (s.rip - base).toNat
  change fetchAt off m = fetchAt off s.mem
  by_cases o : off < functionBytes
  · cases h : decodeAt image off with
    | none => simp only [fetchAt, guard, o, if_true, Bind.bind, h, Option.bind_none]
    | some i =>
      by_cases span : off + i.len ≤ functionBytes
      · have top : (List.range i.len).all
            (fun j => m.read (s.rip + BitVec.ofNat 64 j) == image[off+j]!.toBitVec) =
          (List.range i.len).all
            (fun j => s.mem.read (s.rip + BitVec.ofNat 64 j) == image[off+j]!.toBitVec) := by
          rw [Bool.eq_iff_iff]
          simp only [List.all_eq_true]
          have agrees (j : Nat) (hj : j ∈ List.range i.len) :
              s.mem.read (s.rip + BitVec.ofNat 64 j) = m.read (s.rip + BitVec.ofNat 64 j) := by
            have fits := List.mem_range.mp hj
            apply same
            have addr : s.rip + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off+j) := by
              rw [BitVec.ofNat_add, ← BitVec.add_assoc, Crypto.ARM64.Imported.address_reconstruct]
            rw [addr]
            exact code _ (by omega)
          exact ⟨fun all j hj => by rw [agrees j hj]; exact all j hj,
            fun all j hj => by rw [← agrees j hj]; exact all j hj⟩
        simp only [fetchAt, guard, o, if_true, Bind.bind, Option.bind_some, h, span, top]
      · simp only [fetchAt, guard, o, if_true, Bind.bind, Option.bind_some, h, span, if_false, failure, Alternative.failure, Option.bind_none]
  · simp only [fetchAt, guard, o, if_false, Bind.bind, show (failure : Option Unit) = none from rfl, Option.bind_none]

set_option maxRecDepth 10000 in
theorem fetched_inside_image {base : Val} {s : Cpu} {i : Instr}
    (fetched : fetch base s = some i) (j : Nat) (within : j < i.len) :
    ∃ off < functionBytes, s.rip + BitVec.ofNat 64 j = base + BitVec.ofNat 64 off := by
  unfold fetch at fetched
  let offset := (s.rip - base).toNat
  obtain ⟨_,_,decoded⟩ := Option.bind_eq_some_iff.mp fetched
  obtain ⟨d,_,checked⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨_,span,bytes⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp bytes
  have le : offset + d.len ≤ functionBytes := by
    change (if offset + d.len ≤ functionBytes then some () else none) = _ at span
    split at span <;> first | assumption | contradiction
  have exactD : d = i := Option.some.inj same
  subst d
  refine ⟨offset + j,by omega,?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, Crypto.ARM64.Imported.address_reconstruct]

private theorem stepLoaded_result {base : Val} {s out : Cpu} {i : Instr}
    (fetched : fetch base s = some i) (ran : stepLoaded base s = some out) :
    s.stopped = false ∧ X86.step i s = out := by
  cases h : s.stopped <;> simp_all [stepLoaded, guard]

private theorem replace_self (s : Cpu) : {s with mem := s.mem} = s := by cases s; rfl

theorem runObserved.fetch_footprint {base fuel s out events}
    (ran : runObserved base fuel s = some (out,events)) :
    ∀ e ∈ events, ∀ j < e.instruction.len,
      ∃ off < functionBytes, e.observation.pc + BitVec.ofNat 64 j = base + BitVec.ofNat 64 off := by
  induction fuel generalizing s out events with
  | zero => simp [runObserved] at ran
  | succ fuel ih =>
    cases f : fetch base s with
    | none => simp [runObserved, f] at ran
    | some i =>
      cases t : stepLoaded base s with
      | none => simp [runObserved, f, t] at ran
      | some after =>
        cases a : accessTrace i s with
        | none => simp [runObserved, f, t, a] at ran
        | some accesses =>
          by_cases stop : i.op = .ret
          · simp [runObserved, f, t, a, stop] at ran
            obtain ⟨rfl,rfl⟩ := ran
            intro e member j hj
            obtain rfl := List.mem_singleton.mp member
            exact fetched_inside_image f j hj
          · cases tail : runObserved base fuel after with
            | none => simp [runObserved,f,t,a,stop,tail] at ran
            | some value =>
              rcases value with ⟨finish,tape⟩
              simp [runObserved, f, t, a, stop, tail] at ran
              obtain ⟨rfl,rfl⟩ := ran
              intro e member j hj
              rcases List.mem_cons.mp member with rfl | later
              · exact fetched_inside_image f j hj
              · exact ih tail e later j hj

set_option maxRecDepth 10000 in
theorem runObserved.replay {base : Val} {P : Val → Prop} (env : Environment P)
    (imageScope : ∀ j < functionBytes, P (base + BitVec.ofNat 64 j))
    {fuel s out events} (ran : runObserved base fuel s = some (out,events))
    (local_ : ∀ e ∈ events, localForm e.instruction = true)
    (reads : TraceReads P events) (tick : Nat) (m : Mem)
    (same : MemoryAgrees P s.mem m) :
    ∃ result, runScheduled base env fuel tick {s with mem := m} = some (result,events) ∧
      result = {out with mem := result.mem} ∧ MemoryAgrees P out.mem result.mem := by
  induction fuel generalizing s out events tick m with
  | zero => simp [runObserved] at ran
  | succ fuel ih =>
    cases f : fetch base s with
    | none => simp [runObserved, f] at ran
    | some i =>
      cases a : accessTrace i s with
      | none => simp [runObserved, f, a] at ran
      | some accesses =>
        cases t : stepLoaded base s with
        | none => simp [runObserved, f, t] at ran
        | some after =>
          let q := env.memory tick {s with mem := m}
          have protectedNow : MemoryAgrees P s.mem q := fun p hp =>
            (same p hp).trans (env.protects tick {s with mem := m} p hp)
          have fromFetch : fetch base {s with mem := q} = some i :=
            (fetch_same P base s q protectedNow imageScope).trans f
          obtain ⟨live, stepEq⟩ := stepLoaded_result f t
          let next := X86.step i {s with mem := q}
          have fromNext : stepLoaded base {s with mem := q} = some next := by
            have live' : ({s with mem := q} : Cpu).stopped = false := live
            simp [stepLoaded, guard, live', fromFetch, next]
          have fromAccess : accessTrace i {s with mem := q} = some accesses :=
            (accessTrace_replace_memory i s q).trans a
          let e := Event.of i s after accesses
          have resultStep (member : e ∈ events) :
              next = {after with mem := next.mem} ∧ MemoryAgrees P after.mem next.mem := by
            have res := step_memory_locality P i s q protectedNow (local_ e member) live a (reads e member)
            simpa only [stepEq] using res
          have eventStep (member : e ∈ events) : Event.of i {s with mem := q} next accesses = e := by
            unfold Event.of e
            have pc : next.rip = after.rip := by have h := congrArg Cpu.rip (resultStep member).1; exact h
            have sp : next.regs.get .rsp = after.regs.get .rsp := by
              have h := congrArg (fun c : Cpu => c.regs.get .rsp) (resultStep member).1
              exact h
            rw [pc, sp]
            rfl
          have resume_eq : ({ {s with mem := m} with mem := env.memory tick {s with mem := m}} : Cpu) =
              {s with mem := q} := rfl
          by_cases stop : i.op = .ret
          · simp only [runObserved, f, t, a, Option.bind_some, Bind.bind, stop, if_true, pure, Pure.pure,
              Option.some.injEq, Prod.mk.injEq] at ran
            obtain ⟨rfl,rfl⟩ := ran
            have member : e ∈ [e] := by simp
            refine ⟨next, ?_, resultStep member⟩
            simp only [runScheduled, resume_eq, fromFetch, fromNext, fromAccess, Option.bind_some, Bind.bind, stop, if_true,
              pure, Pure.pure, eventStep member]
            rfl
          · cases tail : runObserved base fuel after with
            | none => simp [runObserved,f,t,a,stop,tail] at ran
            | some value =>
              rcases value with ⟨finish,tape⟩
              simp only [runObserved, f, t, a, Option.bind_some, Bind.bind, stop, if_false, tail, pure, Pure.pure,
                Option.some.injEq, Prod.mk.injEq] at ran
              obtain ⟨rfl,rfl⟩ := ran
              have member : e ∈ e :: tape := by simp
              obtain ⟨finished, resumed, pair⟩ := ih tail
                (fun e he => local_ e (List.mem_cons_of_mem _ he))
                (fun e he => reads e (List.mem_cons_of_mem _ he))
                (tick+1) next.mem (resultStep member).2
              refine ⟨finished, ?_, pair⟩
              have actualTail := (resultStep member).1
              rw [runScheduled]
              simp only [resume_eq, fromFetch, fromNext, fromAccess, Bind.bind, Option.bind_some, stop, if_false, eventStep member]
              rw [actualTail, resumed]
              rfl

def protectedBytes (base : Val) (s : Cpu) (extent : Nat) (p : Val) : Prop :=
  (callMemory base s extent).scope.protected p ∨ (returnSlot s).Contains p

def borrowScope (base : Val) (s : Cpu) (extent : Nat) : Crypto.Baseline.BorrowScope where
  shared p := (callMemory base s extent).scope.shared p ∨ (returnSlot s).Contains p
  exclusive := (callMemory base s extent).scope.exclusive

structure AuthorizedTrace (base : Val) (s : Cpu) (extent : Nat) (authority : Crypto.Baseline.Authority)
    (events : List Event) : Prop where
  reads : ∀ e ∈ events, ∀ p, ObservedByte e.observation.accesses false p →
    protectedBytes base s extent p ∧ authority.readable p ∧ X86.canonical p = true
  writes : ∀ e ∈ events, ∀ p, ObservedByte e.observation.accesses true p →
    (borrowScope base s extent).exclusive p ∧ authority.writable p ∧ X86.canonical p = true

private theorem span_in_region (r : Crypto.Baseline.Region) (valid : r.Valid) {p : Val}
    (inSpan : Span r.base r.bytes p) : r.Contains p := by
  obtain ⟨j,hj,rfl⟩ := inSpan
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ valid j hj

theorem CallerEntry.trace_authority {base s message extent authority}
    (entry : CallerEntry base s message extent authority) {events}
    (bounds : BoundedAccesses (NativeReads base s message.bytes) (NativeWrites s) events) :
    AuthorizedTrace base s extent authority events := by
  let mem := callMemory base s extent
  let valid := entry.memory
  have payload : (mem.payload message).base = payloadAddress s := by
    change s.regs.get .rdi + BitVec.ofNat 64 message.offset = _
    rw [payloadAddress, entry.offset]
  have frame (p : Val) (hit : Span (stackBuffer s) 128 p) : mem.frame.Contains p := by
    obtain ⟨j,hj,rfl⟩ := hit
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ valid.frameValid j (by change j < 136; omega)
  constructor
  · intro e member p observed
    obtain ⟨a,ha,read,hit⟩ := observed
    have presence := bounds e member a ha p hit
    simp only [read, Bool.false_eq_true, if_false] at presence
    rcases presence with header | input | stack | code | slot
    · have h := valid.header_inside (span_in_region mem.header valid.header_valid header)
      exact ⟨.inl (.inl (.inl h)),valid.inputRead _ h,entry.canonical _ (.inl (.inl h))⟩
    · rw [← payload] at input
      have h := valid.payload_inside (span_in_region (mem.payload message) valid.payload_valid input)
      exact ⟨.inl (.inl (.inl h)),valid.inputRead _ h,entry.canonical _ (.inl (.inl h))⟩
    · have h := frame p stack
      exact ⟨.inl (.inr (.inr h)),valid.frameRead _ h,entry.canonical _ (.inr (.inr h))⟩
    · have h := span_in_region mem.image valid.imageValid code
      exact ⟨.inl (.inl (.inr h)),valid.imageRead _ h,entry.canonical _ (.inl (.inr h))⟩
    · have h := span_in_region (returnSlot s) entry.slotValid slot
      exact ⟨.inr h,(entry.slotRead p h).1,(entry.slotRead p h).2⟩
  · intro e member p observed
    obtain ⟨a,ha,write,hit⟩ := observed
    have presence := bounds e member a ha p hit
    simp only [write, if_true] at presence
    rcases presence with stack | digest
    · have h := frame p stack
      exact ⟨.inr h,valid.frameWrite _ h,entry.canonical _ (.inr (.inr h))⟩
    · have h := span_in_region mem.digest valid.digestValid digest
      exact ⟨.inl h,valid.digestWrite _ h,entry.canonical _ (.inr (.inl h))⟩

def Event.report (e : Event) : Crypto.Baseline.AccessEvent where
  reads p := Span e.observation.pc e.instruction.len p ∨ ObservedByte e.observation.accesses false p
  writes p := ObservedByte e.observation.accesses true p
  releases _ := False
  changesProtection _ := False

theorem AuthorizedTrace.call_access {base s extent authority events} (grants : AuthorizedTrace base s extent authority events)
    (fetchScope : ∀ e ∈ events, ∀ j < e.instruction.len,
      protectedBytes base s extent (e.observation.pc + BitVec.ofNat 64 j))
    {e : Event} (member : e ∈ events) : Crypto.Baseline.CallAccess (borrowScope base s extent) e.report := by
  refine ⟨?_,fun p hp => (grants.writes e member p hp).1,fun _ h => h,fun _ h => h⟩
  intro p hit
  have protects : protectedBytes base s extent p := by
    rcases hit with ⟨j,hj,rfl⟩ | read
    · exact fetchScope e member j hj
    · exact (grants.reads e member p read).1
  rcases protects with (shared | exclusive) | slot
  · exact .inl (.inl shared)
  · exact .inr exclusive
  · exact .inl (.inr slot)

theorem native_scheduled_first_return {base s message extent authority}
    (entry : CallerEntry base s message extent authority)
    (env : Environment (protectedBytes base s extent)) (tick : Nat) :
    ∃ out events, runScheduled base env (nativeCallCode message.bytes).length tick s = some (out,events) ∧
      (∃ serial, runObserved base (nativeCallCode message.bytes).length s = some (serial,events) ∧
        events.map Event.instruction = nativeCallCode message.bytes ∧ NativeResult s serial message.bytes) ∧
      out.stopped = false ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8 ∧ out.regs.get .rax = 0 ∧
      (∀ reg, ShouldPreserve reg → out.regs.get reg = s.regs.get reg) ∧
      stablePlatform out = stablePlatform s ∧
      AuthorizedTrace base s extent authority events ∧
      (∀ e ∈ events, ∀ j < e.instruction.len,
        protectedBytes base s extent (e.observation.pc + BitVec.ofNat 64 j) ∧
        authority.executable (e.observation.pc + BitVec.ofNat 64 j) ∧
        X86.canonical (e.observation.pc + BitVec.ofNat 64 j) = true) ∧
      (∀ e ∈ events, Crypto.Baseline.CallAccess (borrowScope base s extent) e.report) ∧
      outputBytes out.mem (s.regs.get .rsi) = EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes := by
  obtain ⟨serial,events,ran,tape,result,steps,digest⟩ := native_observed_first_return_with_steps base s message.bytes entry.native
  have imageScope (j : Nat) (hj : j < functionBytes) : protectedBytes base s extent (base + BitVec.ofNat 64 j) :=
    .inl (.inl (.inr (Crypto.ARM64.Imported.caller_region_contains_offset _ entry.memory.imageValid j
      (Nat.lt_of_lt_of_le hj (show functionBytes ≤ image.size by decide +kernel)))))
  have local_ : ∀ e ∈ events, localForm e.instruction = true := by
    intro e he
    have listed : e.instruction ∈ nativeCallCode message.bytes := by
      rw [← tape]
      exact List.mem_map_of_mem he
    exact List.all_eq_true.mp (native_tape_local message.bytes) _ listed
  have grants := entry.trace_authority (native_observed_data_footprint entry.native ran tape)
  have footprint : TraceReads (protectedBytes base s extent) events := fun e he p hp =>
    (grants.reads e he p hp).1
  obtain ⟨out,walk,cpu,cells⟩ := runObserved.replay env imageScope ran local_ footprint tick s.mem
    (fun _ _ => rfl)
  have actual : runScheduled base env (nativeCallCode message.bytes).length tick s = some (out,events) :=
    (congrArg (runScheduled base env (nativeCallCode message.bytes).length tick) (replace_self s)).symm.trans walk
  have output : outputBytes out.mem (s.regs.get .rsi) = outputBytes serial.mem (s.regs.get .rsi) := by
    unfold outputBytes
    apply congrArg (fun f : Fin 32 → UInt8 => ByteArray.mk (Array.ofFn f))
    funext j
    let i := j.val
    have hi := j.isLt
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ entry.memory.digestValid i hi
    have same := cells _ (.inl (.inr (.inl hit)))
    change serial.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i) =
      out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i) at same
    change UInt8.ofNat (out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i)).toNat =
      UInt8.ofNat (serial.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i)).toNat
    rw [same]
  have fetchAuthorized (e : Event) (member : e ∈ events) (j : Nat) (fits : j < e.instruction.len) :
      let p := e.observation.pc + BitVec.ofNat 64 j
      protectedBytes base s extent p ∧ authority.executable p ∧ X86.canonical p = true := by
    obtain ⟨off, within, address⟩ := runObserved.fetch_footprint ran e member j fits
    dsimp only
    rw [address]
    have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ entry.memory.imageValid off
      (Nat.lt_of_lt_of_le within (show functionBytes ≤ image.size by decide +kernel))
    exact ⟨.inl (.inl (.inr inside)),entry.execute off within, entry.canonical _ (.inl (.inr inside))⟩
  refine ⟨out,events,actual,⟨serial,ran,tape,result⟩,
    by have eq := congrArg Cpu.stopped cpu; exact eq.trans result.live,
    by have eq := congrArg Cpu.rip cpu; exact eq.trans result.pc,
    by have eq := congrArg (fun c : Cpu => c.regs.get .rsp) cpu; exact eq.trans result.stack,
    by have eq := congrArg (fun c : Cpu => c.regs.get .rax) cpu; exact eq.trans result.status,
    fun reg saved => by have eq := congrArg (fun c : Cpu => c.regs.get reg) cpu; exact eq.trans (result.saved reg saved),
    by
      have h := congrArg stablePlatform cpu
      have eq : stablePlatform out = stablePlatform serial := h
      exact eq.trans (steps.platform (native_tape_platform message.bytes)),
    grants,fetchAuthorized,fun e he => grants.call_access (fun f hf j hj => (fetchAuthorized f hf j hj).1) he,
    output.trans digest⟩

theorem report_race_free {base s extent e environment}
    (call : Crypto.Baseline.CallAccess (borrowScope base s extent) (Event.report e))
    (outside : Crypto.Baseline.EnvironmentAccess (borrowScope base s extent) environment) :
    ¬ Crypto.Baseline.DataRace (Event.report e) environment :=
  Crypto.Baseline.borrow_accesses_race_free _ _ _ call outside

end Crypto.X86_64.SHA
