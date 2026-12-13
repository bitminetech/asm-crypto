import Proofs.KzgCellIndices.X86Trace
import Proofs.KzgCellIndices.ReadFootprint
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.KzgCellIndices.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.KzgCellIndices
open Crypto.X86_64 (Event Environment ReportedAccess platformState savedReg byteView ReadsAgree)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.X86_64 (Replay ScheduledExecution LocalForm CodeAuthority DataPermitted loaded localAccesses fetch_agrees local_memory_effect localAccesses_overlay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)

def inputCount (s : Cpu) : Nat := (loadedCount s).toNat

def countRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 8⟩

def publicInput (s : Cpu) : List IndexBytes :=
  inputs (s.mem.readSize .q) (s.regs.get .rdi) (inputCount s)

def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (⟨base, 39⟩ : Region).Contains p ∨ (returnRegion s).Contains p ∨ (countRegion s).Contains p ∨
    (indicesRegion (s.regs.get .rdi) (inputCount s)).Contains p
  exclusive _ := False

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  live : cpu.ms = none
  pc : cpu.rip = base
  codeValid : (⟨base, 39⟩ : Region).Valid
  image : loaded instructions base cpu
  executable : ∀ j < Crypto.Keccak256.byteLength instructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  aligned : inputCount cpu ≠ 0 → (cpu.regs.get .rdi).toNat % 8 = 0
  countAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  countValid : (countRegion cpu).Valid
  countReadable : DataPermitted authority ⟨false, cpu.regs.get .rsi, 8⟩
  extent : (indicesRegion (cpu.regs.get .rdi) (inputCount cpu)).Valid
  inputReadable : ∀ p, (indicesRegion (cpu.regs.get .rdi) (inputCount cpu)).Contains p →
    canonical p = true ∧ authority.readable p
  retValid : (returnRegion cpu).Valid
  retReadable : DataPermitted authority ⟨false, cpu.regs.get .rsp, 8⟩
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true

def Invocation.Environment {base : Val} (call : Invocation base) :=
  Crypto.X86_64.Environment (scope base call.cpu)

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  value : out.regs.get .rax = BitVec.ofNat 64 (upstreamStatus (publicInput call.cpu))
  returns : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  platform : platformState out = platformState call.cpu
  frame : ∀ p, (scope base call.cpu).protected p → out.mem.read p = call.cpu.mem.read p

structure TimingProfile where
  cost : Instr → Cpu → List DataAccess → Nat
  observedCost : Event → Nat
  law : ∀ i s accesses, LocalForm i → cost i s accesses = observedCost (s.rip, i, accesses)

def units : TimingProfile := ⟨fun _ _ _ => 1, fun _ => 1, fun _ _ _ _ => rfl⟩

def TimingProfile.traceCost (profile : TimingProfile) (events : List Event) : Nat :=
  (events.map profile.observedCost).sum

inductive Costed (base : Val) (authority : Authority) (profile : TimingProfile) {borrow : BorrowScope}
    (env : Environment borrow) : Nat → Cpu → List Event → Cpu → Nat → Prop where
  | nil (tick : Nat) (s : Cpu) : Costed base authority profile env tick s [] s 0
  | step {tick : Nat} {s out : Cpu} {i : Instr} {events : List Event} {data : List DataAccess} {cost : Nat}
      (live : s.ms = none) (fetched : Crypto.Poly1305.X86_64.fetch instructions base {s with mem := env.memory tick s} = some i)
      (form : LocalForm i) (observed : localAccesses s i = some data)
      (grants : PermittedAccesses authority s i data)
      (later : Costed base authority profile env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events out cost) :
      Costed base authority profile env tick s ((s.rip, i, data) :: events) out
        (profile.cost i {s with mem := env.memory tick s} data + cost)

private theorem costed {base : Val} {authority : Authority} {borrow : BorrowScope} {env : Environment borrow}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (run : ScheduledExecution instructions base authority env tick s events out) (profile : TimingProfile) :
    Costed base authority profile env tick s events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | @step tick s out i events data live fetched form seen grants _ ih =>
    have cost := profile.law i {s with mem := env.memory tick s} data form
    change profile.cost i {s with mem := env.memory tick s} data = profile.observedCost (s.rip, i, data) at cost
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← cost]
    exact .step live fetched form seen grants ih

private theorem Costed.erase {base : Val} {authority : Authority} {borrow : BorrowScope} {env : Environment borrow}
    {tick : Nat} {s out : Cpu} {events : List Event} {profile : TimingProfile} {cost : Nat}
    (run : Costed base authority profile env tick s events out cost) :
    ScheduledExecution instructions base authority env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form seen grants _ ih => exact .step live fetched form seen grants ih

private theorem image_bytes : Crypto.Keccak256.byteLength instructions = 39 := by decide +kernel

private theorem code_right {base : Val} (call : Invocation base) (j : Nat) (inside : j < 39) :
    canonical (base + BitVec.ofNat 64 j) = true :=
  (call.executable j (by rwa [image_bytes])).1

/-- The call has no writable footprint. The fragment proof can therefore use
a write-free authority while retaining the caller's read and execute grants. -/
private def readOnly (authority : Authority) : Authority :=
  { authority with writable := fun _ => False }

private theorem replay_restore_authority {base : Val} {authority : Authority} {s out : Cpu}
    {code : List Instr} {events : List Event}
    (run : Replay instructions base (readOnly authority) s code events out) :
    Replay instructions base authority s code events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    refine .step live fetched form observed ⟨grants.1, ?_⟩ ih
    intro access member p byte
    have allowed := grants.2 access member p byte
    refine ⟨allowed.1, ?_⟩
    split <;> rename_i writes
    · have impossible : False := by simpa only [if_pos writes, readOnly] using allowed.2
      exact impossible.elim
    · simpa only [if_neg writes, readOnly] using allowed.2

private theorem reads_all {base : Val} (call : Invocation base) (j : Nat) (inside : j < inputCount call.cpu) :
    DataPermitted call.authority ⟨false, call.cpu.regs.get .rdi + BitVec.ofNat 64 (8 * j), 8⟩ := by
  intro p byte
  obtain ⟨i, fit, rfl⟩ := byte
  change i < 8 at fit
  apply call.inputReadable
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ call.extent _ (by change 8 * j + i < 8 * inputCount call.cpu; omega)

private abbrev Owns (borrow : BorrowScope) (events : List Event) :=
  ∀ e ∈ events, CallAccess borrow (ReportedAccess e.1 e.2.1 e.2.2)

private theorem own_observation {borrow : BorrowScope} {pc : Val} {op : Instr}
    {data : List DataAccess} (code : Window borrow.protected pc op.len)
    (reads : ∀ a ∈ data, a.write = false ∧ Window borrow.protected a.address a.bytes) :
    CallAccess borrow (ReportedAccess pc op data) := by
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro _ (⟨j, fit, rfl⟩ | ⟨a, hit, _, j, fit, rfl⟩)
    · exact code j fit
    · exact (reads a hit).2 j fit
  · rintro _ ⟨a, hit, write, _, _, _⟩
    rw [(reads a hit).1] at write
    contradiction

private theorem own_empty {borrow : BorrowScope} {pc : Val} {op : Instr}
    (code : Window borrow.protected pc op.len) : CallAccess borrow (ReportedAccess pc op []) :=
  own_observation code (by simp)

private theorem own_read {borrow : BorrowScope} {pc ptr : Val} {op : Instr}
    (code : Window borrow.protected pc op.len) (data : Window borrow.protected ptr 8) :
    CallAccess borrow (ReportedAccess pc op [⟨false, ptr, 8⟩]) :=
  own_observation code (by rintro _ hit; obtain rfl := List.mem_singleton.mp hit; exact ⟨rfl, data⟩)

private theorem own_finish {borrow : BorrowScope} {pc sp : Val} (status : Status)
    (code : Window borrow.protected pc 6) (stack : Window borrow.protected sp 8) :
    Owns borrow (finishTrace pc sp status) := by
  intro e hit
  simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact own_empty (by simpa using code.sub 0 5 (by decide))
  · exact own_read (code.sub 5 1 (by decide)) stack

private theorem own_scan {borrow : BorrowScope} {pc sp : Val}
    (code : Window borrow.protected pc 31) (stack : Window borrow.protected sp 8)
    (indices : List IndexBytes) (ptr : Val) (region : Window borrow.protected ptr (8 * indices.length)) :
    Owns borrow (scanTrace pc ptr sp indices) := by
  induction indices generalizing ptr with
  | nil => exact own_finish .ok (by simpa using code.sub 0 6 (by decide)) stack
  | cons i rest ih =>
    have words : Window borrow.protected ptr (8 * (rest.length + 1)) := region
    intro e hit
    simp only [scanTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (rfl | rfl) | hit
    · exact own_read (by simpa using code.sub 0 7 (by decide)) words.head
    · exact own_empty (code.sub 7 2 (by decide))
    by_cases valid : indexValue i < cellsPerExtendedBlob
    · simp only [valid, if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (rfl | rfl | rfl) | hit
      · exact own_empty (code.sub 9 4 (by decide))
      · exact own_empty (code.sub 13 4 (by decide))
      · exact own_empty (code.sub 17 2 (by decide))
      cases rest with
      | nil => exact own_finish .ok (code.sub 19 6 (by decide)) stack e hit
      | cons j js => exact ih (ptr + 8) words.tail e (by simpa using hit)
    · simp only [valid, if_false] at hit
      exact own_finish .cellIndex (code.sub 25 6 (by decide)) stack e hit

private theorem call_accesses {base : Val} (call : Invocation base)
    (events : List Event) {out : Cpu}
    (run : Replay instructions base call.authority call.cpu (pointerCode (publicInput call.cpu)) events out) :
    Owns (scope base call.cpu) events := by
  let s := call.cpu
  let borrow := scope base s
  have code : Window borrow.protected base 39 := fun j h =>
    .inl (.inl (caller_region_contains_offset _ call.codeValid j h))
  have stack : Window borrow.protected (s.regs.get .rsp) 8 := fun j h =>
    .inl (.inr (.inl (caller_region_contains_offset _ call.retValid j h)))
  have count : Window borrow.protected (s.regs.get .rsi) 8 := fun j h =>
    .inl (.inr (.inr (.inl (caller_region_contains_offset _ call.countValid j h))))
  have data : Window borrow.protected (s.regs.get .rdi) (8 * (publicInput s).length) := by
    rw [show (publicInput s).length = inputCount s by simp [publicInput, inputs_length]]
    exact fun j h => .inl (.inr (.inr (.inr (caller_region_contains_offset _ call.extent j h))))
  have trace := pointer_observes base s call.pc call.live
    (code_right call 8 (by decide)) (code_right call 27 (by decide)) (code_right call 33 (by decide))
  change Crypto.Poly1305.X86_64.observations (pointerCode (publicInput s)) s =
    (s.rip, loadCount, [⟨false, s.regs.get .rsi, 8⟩]) ::
      invocationTrace (s.rip + 3) (s.regs.get .rdi) (s.regs.get .rsp) (publicInput s) at trace
  rw [run.observations_eq]
  change Owns borrow (Crypto.Poly1305.X86_64.observations (pointerCode (publicInput s)) s)
  rw [trace, show s.rip = base from call.pc]
  intro e hit
  rcases List.mem_cons.mp hit with rfl | hit
  · exact own_read (by simpa using code.sub 0 3 (by decide)) count
  simp only [invocationTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl) | hit
  · exact own_empty (code.sub 3 3 (by decide))
  · exact own_empty (by simpa only [BitVec.add_assoc] using code.sub 6 2 (by decide))
  cases empty : (publicInput s).isEmpty
  · apply own_scan (code.sub 8 31 (by decide)) stack (publicInput s) (s.regs.get .rdi) data e
    simpa only [empty, Bool.false_eq_true, if_false, BitVec.add_assoc] using hit
  · have none := List.isEmpty_iff.mp empty
    rw [none] at hit
    exact own_finish .ok (code.sub 27 6 (by decide)) stack e (by simpa [scanTrace, BitVec.add_assoc] using hit)

private theorem replay_scheduled {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : Replay bytes base authority s code events t)
    {scope : BorrowScope} (env : Environment scope) (owned : Owns scope events)
    (image : ∀ j < Crypto.Keccak256.byteLength bytes, scope.protected (base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledExecution bytes base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t i tail events data live fetched form observed grants later ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have access := owned _ List.mem_cons_self
    have read : ReadsAgree data s.mem incoming := fun p h => before p (access.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := local_memory_effect i s incoming data form live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (fun e member => owned e (List.mem_cons_of_mem _ member)) (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before image).trans fetched
    have observed' : localAccesses current i = some data := by
      rw [localAccesses_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change ScheduledExecution bytes base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed


theorem run_call {base : Val} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay instructions base call.authority call.cpu (pointerCode (publicInput call.cpu)) events serial ∧
      ScheduledExecution instructions base call.authority env 0 call.cpu events out ∧
      events.length ≤ 5 * inputCount call.cpu + 5 ∧ Result call out ∧
      ∀ e ∈ events, CallAccess (scope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let s := call.cpu
  have code : CodeAuthority instructions base (readOnly call.authority) :=
    ⟨call.executable, fun _ _ h => h⟩
  obtain ⟨events, readOnlyReplay, result, platform, saved⟩ := pointer_native s (readOnly call.authority) call.pc
    call.live call.image code
    (code_right call 8 (by decide)) (code_right call 27 (by decide)) (code_right call 33 (by decide))
    call.link call.retReadable call.countReadable (reads_all call)
  have replay := replay_restore_authority readOnlyReplay
  have kept (j : Nat) (inside : j < Crypto.Keccak256.byteLength instructions) :
      (scope base s).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inl (caller_region_contains_offset _ call.codeValid j (by rwa [image_bytes] at inside)))
  have owned := call_accesses call events replay
  obtain ⟨mem, actual, agreement⟩ := replay_scheduled replay env owned kept 0 s.mem (KeepsBorrowed.refl _ _)
  have initial : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  rw [initial] at actual
  have steps : events.length ≤ 5 * inputCount s + 5 := by
    rw [replay.event_count]
    have h := invocation_bound (publicInput s)
    change (invocationCode (publicInput s)).length + 1 ≤ 5 * inputCount s + 5
    rw [show inputCount s = (publicInput s).length by simp [publicInput, inputs_length]]
    omega
  refine ⟨_, _, events, replay, actual, steps,
    ⟨result.value.trans (congrArg (BitVec.ofNat 64) (check_number_upstream (publicInput s))),
      result.returnTo, result.stack, result.running, saved, platform, ?_⟩,
    owned⟩
  intro p owner
  exact (agreement p owner).trans (congrArg (·.read p) result.memory)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => scope base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound call := 5 * inputCount call.cpu + 5
  scheduled := fun {base} call env events out => ScheduledExecution instructions base call.authority env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => Costed base call.authority profile env 0 call.cpu events out cost
  samePublic a b := a.cpu.regs.get .rdi = b.cpu.regs.get .rdi ∧
    a.cpu.regs.get .rsp = b.cpu.regs.get .rsp ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp) ∧
    a.cpu.regs.get .rsi = b.cpu.regs.get .rsi ∧ publicInput a.cpu = publicInput b.cpu

namespace kzg_check_cell_indices

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => units) ?_
  · intro base call env
    obtain ⟨_, out, events, _, run, bound, result, owns⟩ := run_call call env
    exact ⟨out, events, run, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ owns e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_, outA, eventsA, replayA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨_, outB, eventsB, replayB, runB, _, _, _⟩ := run_call b envB
    have trace : eventsA = eventsB := by
      rw [replayA.observations_eq, replayB.observations_eq]
      unfold publicInput inputCount
      rw [pointer_observes base a.cpu a.pc a.live
          (code_right a 8 (by decide)) (code_right a 27 (by decide)) (code_right a 33 (by decide)),
        pointer_observes base b.cpu b.pc b.live
          (code_right b 8 (by decide)) (code_right b 27 (by decide)) (code_right b 33 (by decide)),
        a.pc, b.pc, same.1, same.2.1, same.2.2.2.1]
      have inputsEqual := same.2.2.2.2
      unfold publicInput inputCount at inputsEqual
      rw [same.1] at inputsEqual
      rw [inputsEqual]
    rw [← trace] at runB
    exact ⟨outA, outB, eventsA, _, costed runA profile, costed runB profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end kzg_check_cell_indices
end Crypto.KzgCellIndices.X86_64
