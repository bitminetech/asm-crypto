import Proofs.Poly1305.X86CallSites
import Proofs.Poly1305.X86Fragments

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength)

inductive LinkedForm (i : Instr) : Prop where
  | localInstruction (form : LocalForm i)
  | directCall (disp : Val) (form : i = ⟨.call (.rel disp), 5⟩)

private theorem LinkedForm.memory_effect {i : Instr} (form : LinkedForm i) (s : Cpu) (other : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : localAccesses s i = some data)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | localInstruction localForm => exact local_memory_effect i s other data localForm live observed reads
  | directCall disp same =>
    subst i
    by_cases canonicalTarget : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live canonicalTarget,
        step_call_rel (s := {s with mem := other}) _ live canonicalTarget]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at observed
      obtain rfl := Option.some.inj observed
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [X86.step, Cpu.stopped, live, Cpu.halt, canonicalTarget, MemoryEffect.apply]

inductive LinkedReplay (routines : List CallRoutine) (base : Val) (authority : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay routines base authority s [] s
  | step {s t : Cpu} {r : CallRoutine} {i : Instr} {events : List Event} {data : List DataAccess}
      (member : r ∈ routines) (live : s.ms = none)
      (fetched : fetch (routineInstructions r) (routineAddress base r) s = some i)
      (form : LinkedForm i) (observed : localAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedReplay routines base authority (X86.step i s) events t) :
      LinkedReplay routines base authority s ((s.rip, i, data) :: events) t

theorem Replay.linked {routines : List CallRoutine} {base : Val} {r : CallRoutine} {authority : Authority}
    {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay (routineInstructions r) (routineAddress base r) authority s ops events t)
    (member : r ∈ routines) : LinkedReplay routines base authority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih => exact .step member live fetched (.localInstruction form) observed grants ih

theorem LinkedReplay.append {routines : List CallRoutine} {base : Val} {authority : Authority} {s t u : Cpu}
    {a b : List Event} (one : LinkedReplay routines base authority s a t)
    (other : LinkedReplay routines base authority t b u) : LinkedReplay routines base authority s (a ++ b) u := by
  induction one with
  | nil => exact other
  | step member live fetched form observed grants _ ih => exact .step member live fetched form observed grants (ih other)

theorem call_replay {routines : List CallRoutine} {base : Val} {authority : Authority}
    (label : CallLabel) (s : Cpu) (member : label.caller ∈ routines) (site : s.rip = callPC base label)
    (code : loaded (routineInstructions label.caller) (routineAddress base label.caller) s)
    (live : s.ms = none) (target : canonical (routineAddress base label.callee) = true)
    (grants : PermittedAccesses authority s (callInstruction label) [⟨true, s.regs.get .rsp - 8#64, 8⟩]) :
    LinkedReplay routines base authority s [(s.rip, callInstruction label, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base label)
        regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
        rip := routineAddress base label.callee } := by
  obtain ⟨fetched, effect⟩ := checked_call label s site code live target
  rw [← effect]
  exact .step member live fetched (.directCall (encoding label).displacement rfl) rfl grants (.nil _)

theorem LinkedReplay.keeps_code {routines : List CallRoutine} {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay routines base authority s events t)
    {bytes : List (Array UInt8)} {address : Val} (entry : CodeAuthority bytes address authority)
    (loadedBefore : loaded bytes address s) : loaded bytes address t := by
  induction run with
  | nil => exact loadedBefore
  | @step s t r i events data _ live _ form observed grants _ ih =>
    apply ih
    obtain ⟨effect, touch, memory, _⟩ := form.memory_effect s s.mem data live observed (fun _ _ => rfl)
    intro j inside
    let p := address + BitVec.ofNat 64 j
    have noStore : ¬effect.touches p := by
      intro hit
      obtain ⟨a, present, writes, witness⟩ := touch p hit
      have allowed := (grants.2 a present p witness).2
      exact entry.separate p (entry.code j inside).2 (by simpa [writes] using allowed)
    change UInt8.ofBitVec ((X86.step i s).mem.read p) = _
    rw [memory, effect.frame _ _ noStore]
    exact loadedBefore j inside

theorem LinkedReplay.keeps_unwritable {routines : List CallRoutine} {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay routines base authority s events t)
    (p : Val) (readonly : ¬authority.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t r i trace data _ live _ form observed grants _ ih =>
    obtain ⟨effect, touch, memory, _⟩ := form.memory_effect s s.mem data live observed (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨a, present, writes, witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 a present p witness).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ unstored)

theorem LinkedReplay.borrowed_accesses {routines : List CallRoutine} {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay routines base authority s events t)
    {scope : BorrowScope} (grant : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ _ _ allowed _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact authorized_event grant (fun p hit => (allowed.1 p hit).2)
        (fun a member p hit => (allowed.2 a member p hit).2)
    · exact ih e later

inductive LinkedSchedule (routines : List CallRoutine) (base : Val) (authority : Authority)
    {scope : BorrowScope} (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : LinkedSchedule routines base authority env tick s [] s
  | step {tick : Nat} {s t : Cpu} {r : CallRoutine} {i : Instr} {events : List Event} {data : List DataAccess}
      (member : r ∈ routines) (live : s.ms = none)
      (fetched : fetch (routineInstructions r) (routineAddress base r) {s with mem := env.memory tick s} = some i)
      (form : LinkedForm i) (observed : localAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedSchedule routines base authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events t) :
      LinkedSchedule routines base authority env tick s ((s.rip, i, data) :: events) t

theorem LinkedReplay.scheduled {routines : List CallRoutine} {base : Val} {authority : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay routines base authority s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope authority)
    (image : ∀ r ∈ routines, ∀ j < byteLength (routineInstructions r),
      scope.protected (routineAddress base r + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule routines base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t r i events data member live fetched form observed grants _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a location p h => (grants.2 a location p h).2)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := form.memory_effect s incoming data live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before (image r member)).trans fetched
    have observed' : localAccesses current i = some data := by rw [localAccesses_overlay, observed]
    refine ⟨out, .step member live atSite form observed' grants ?_, preserved⟩
    change LinkedSchedule routines base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

end Crypto.Poly1305.X86_64
