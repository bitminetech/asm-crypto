import Proofs.X86_64.SHABlockFetch
import Proofs.X86_64.MemoryEffect

namespace Crypto.X86_64.SHA

open X86

open Crypto.ARM64.Imported (InstructionObservation DataAccess)

def accessTrace (i : Instr) (s : Cpu) : Option (List Crypto.ARM64.Imported.DataAccess) :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vload _ _ ea => some [⟨false, ea.addr s nr, 16⟩]
  | .vstore _ ea _ => some [⟨true, ea.addr s nr, 16⟩]
  | .vmov .. | .vbin .. | .vshuf .. | .vshufb .. | .valignr .. | .vsha .. => some []
  | _ => Crypto.X86_64.dataAccesses i s

structure Event where
  instruction : Instr
  observation : InstructionObservation

def Event.of (i : Instr) (s after : Cpu)
    (accesses : List Crypto.ARM64.Imported.DataAccess) : Event :=
  ⟨i, ⟨s.rip, after.rip, s.regs.get .rsp, after.regs.get .rsp, accesses⟩⟩

def runObserved (base : Val) : Nat → Cpu → Option (Cpu × List Event)
  | 0, _ => none
  | fuel+1, s => do
    let i ← fetch base s
    let after ← stepLoaded base s
    let accesses ← accessTrace i s
    let event := Event.of i s after accesses
    if i.op = .ret then return (after, [event])
    let (out, events) ← runObserved base fuel after
    return (out, event :: events)

inductive ObservedSteps (base : Val) : List Instr → Cpu → Cpu → List Event → Prop where
  | done (s : Cpu) : ObservedSteps base [] s s []
  | step {i code s mid out a events}
      (fetched : fetch base s = some i) (executed : stepLoaded base s = some mid)
      (accesses : accessTrace i s = some a) (rest : ObservedSteps base code mid out events) :
      ObservedSteps base (i :: code) s out (Event.of i s mid a :: events)

theorem runObserved.toSteps {base fuel s out events}
    (run : runObserved base fuel s = some (out,events)) :
    ObservedSteps base (events.map Event.instruction) s out events := by
  induction fuel generalizing s out events with
  | zero => simp [runObserved] at run
  | succ fuel ih =>
    cases f : fetch base s with
    | none => simp [runObserved,f] at run
    | some i =>
      cases t : stepLoaded base s with
      | none => simp [runObserved,f,t] at run
      | some after =>
        cases a : accessTrace i s with
        | none => simp [runObserved,f,t,a] at run
        | some accesses =>
          by_cases ret : i.op = .ret
          · simp [runObserved,f,t,a,ret] at run
            obtain ⟨rfl,rfl⟩ := run
            exact .step f t a (.done _)
          · cases tail : runObserved base fuel after with
            | none => simp [runObserved,f,t,a,ret,tail] at run
            | some value =>
              rcases value with ⟨finish,tape⟩
              simp [runObserved,f,t,a,ret,tail] at run
              obtain ⟨rfl,rfl⟩ := run
              exact .step f t a (ih tail)

theorem ObservedSteps.splitAt {base left right s out events}
    (run : ObservedSteps base (left ++ right) s out events) :
    ∃ mid a b, events = a ++ b ∧
      ObservedSteps base left s mid a ∧ ObservedSteps base right mid out b := by
  induction left generalizing s events with
  | nil => exact ⟨s,[],events,rfl,.done s,run⟩
  | cons i left ih =>
    cases run with
    | step fetched executed accessed tail =>
      obtain ⟨mid,a,b,rfl,front,back⟩ := ih tail
      exact ⟨mid,_,b,rfl,.step fetched executed accessed front,back⟩

theorem ObservedSteps.toLoaded {base code s out events}
    (run : ObservedSteps base code s out events) :
    LoadedSteps base code s out := by
  induction run with
  | done => exact .nil _
  | step f t _ _ ih => exact .cons f t ih

theorem LoadedSteps.unique {base code s t u}
    (l : LoadedSteps base code s t) (r : LoadedSteps base code s u) : t = u := by
  induction l with
  | nil => cases r; rfl
  | cons _ t _ ih =>
    cases r with
    | cons _ u rest =>
      obtain rfl := Option.some.inj (t.symm.trans u)
      exact ih rest

theorem ObservedSteps.noData {base code s out events}
    (run : ObservedSteps base code s out events)
    (empty : ∀ i ∈ code, ∀ state, accessTrace i state = some []) :
    ∀ e ∈ events, e.observation.accesses = [] := by
  induction run with
  | done => simp
  | step _ _ seen _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | later
    · exact Option.some.inj (seen.symm.trans (empty _ List.mem_cons_self _))
    · exact ih (fun i hit => empty i (List.mem_cons_of_mem _ hit)) e later

def BoundedAccesses (reads writes : Val → Prop) (events : List Event) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e.observation.accesses, ∀ p, DataByte a p → if a.write then writes p else reads p

def Span (base : Val) (length : Nat) (p : Val) : Prop :=
  ∃ j < length, p = base + BitVec.ofNat 64 j

theorem BoundedAccesses.weaken {r w r' w' : Val → Prop} {events}
    (actual : BoundedAccesses r w events) (rBound : ∀ p, r p → r' p) (wBound : ∀ p, w p → w' p) :
    BoundedAccesses r' w' events := by
  intro e mem a hit p byte
  have h := actual e mem a hit p byte
  cases c : a.write <;> simp only [c, Bool.false_eq_true, if_false, if_true] at h ⊢
  · exact rBound p h
  · exact wBound p h

theorem ObservedSteps.noData_bounded {base code s out events}
    (run : ObservedSteps base code s out events)
    (empty : ∀ i ∈ code, ∀ state, accessTrace i state = some []) :
    BoundedAccesses reads writes events := by
  intro e mem a hit
  rw [run.noData empty e mem] at hit
  exact False.elim (List.not_mem_nil hit)

theorem BoundedAccesses.append {r w : Val → Prop} {x y}
    (left : BoundedAccesses r w x) (right : BoundedAccesses r w y) :
    BoundedAccesses r w (x ++ y) := by
  intro e mem
  rcases List.mem_append.mp mem with h | h
  · exact left e h
  · exact right e h

theorem ObservedSteps.exec_of_loaded {base s out i} (fetch : fetch base s = some i)
    (step : stepLoaded base s = some out) : s.stopped = false ∧ X86.step i s = out := by
  cases h : s.stopped <;> simp_all [stepLoaded,guard]

theorem BoundedAccesses.cons {r w : Val → Prop} {head : Event} {tail}
    (first : ∀ a ∈ head.observation.accesses, ∀ p, DataByte a p → if a.write then w p else r p)
    (rest : BoundedAccesses r w tail) :
    BoundedAccesses r w (head :: tail) := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact first
  · exact rest e h

theorem ObservedSteps.bounded_single {base i s out events}
    (actual : ObservedSteps base [i] s out events)
    (bound : ∀ a ∈ (accessTrace i s).getD [], ∀ p, DataByte a p → if a.write then w p else r p) :
    BoundedAccesses r w events := by
  cases actual with
  | step f t data rest =>
    cases rest
    exact BoundedAccesses.cons (by simpa only [data, Option.getD_some] using bound) (by intro e h; cases h)

theorem Event.eq_of_public {i : Instr} {s t a b : Cpu} {left right : List DataAccess}
    (pc : s.rip = t.rip) (next : a.rip = b.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (nextSP : a.regs.get .rsp = b.regs.get .rsp)
    (data : left = right) : Event.of i s a left = Event.of i t b right := by
  simp only [Event.of, pc, next, sp, nextSP, data]

/-- Factoring the concrete linear path by its fetched instruction list. -/
def observeTape : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s =>
    let after := X86.step i s
    Event.of i s after ((accessTrace i s).getD []) :: observeTape rest after

theorem ObservedSteps.trace_eq_tape {base code s out events} (run : ObservedSteps base code s out events) :
    events = observeTape code s := by
  induction run with
  | done => rfl
  | step fetched executed observed _ ih =>
    obtain ⟨_, ran⟩ := ObservedSteps.exec_of_loaded fetched executed
    simp only [observeTape, ran, observed, Option.getD_some, ← ih]

theorem observeTape_append (first last : List Instr) (s : Cpu) :
    observeTape (first ++ last) s =
      observeTape first s ++ observeTape last (first.foldl (fun state i => X86.step i state) s) := by
  induction first generalizing s with
  | nil => rfl
  | cons i code ih => simp only [List.cons_append, observeTape, List.foldl_cons, ih]

theorem ObservedSteps.empty_trace {base s} (run : ObservedSteps base [] s out events) : events = [] := by
  cases run
  rfl

theorem ObservedSteps.single_step {base i s out events}
    (run : ObservedSteps base [i] s out events) : s.stopped = false ∧ X86.step i s = out := by
  cases run with
  | step fetched loaded _ terminal =>
    cases terminal
    exact ObservedSteps.exec_of_loaded fetched loaded

theorem ObservedSteps.single_trace_eq {base i a b c d x y}
    (l : ObservedSteps base [i] a b x) (r : ObservedSteps base [i] c d y)
    (pc : a.rip = c.rip) (sp : a.regs.get .rsp = c.regs.get .rsp)
    (npc : b.rip = d.rip) (nsp : b.regs.get .rsp = d.regs.get .rsp)
    (data : accessTrace i a = accessTrace i c) : x = y := by
  cases l with
  | step f t access tail =>
    cases r with
    | step f' t' access' tail' =>
      cases tail
      cases tail'
      have same := Option.some.inj (access.symm.trans (data.trans access'))
      exact congrArg (fun e => [e]) (Event.eq_of_public pc npc sp nsp same)

theorem ObservedSteps.straight_trace_eq {base code s t out other x y}
    (left : ObservedSteps base code s out x) (right : ObservedSteps base code t other y)
    (rule : ∀ i ∈ code, ∀ state, state.stopped = false →
      (X86.step i state).rip = state.rip + BitVec.ofNat 64 i.len ∧
      (X86.step i state).regs.get .rsp = state.regs.get .rsp ∧ accessTrace i state = some [])
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    x = y ∧ out.rip = other.rip ∧ out.regs.get .rsp = other.regs.get .rsp := by
  induction left generalizing t other y with
  | done =>
    cases right
    exact ⟨rfl,pc,sp⟩
  | @step i code s mid out a xs fetched executed accessed _ ih =>
    cases right with
    | @step _ _ t next _ b ys otherFetch otherExec otherAccess rightTail =>
      obtain ⟨live,ran⟩ := ObservedSteps.exec_of_loaded fetched executed
      obtain ⟨otherLive,otherRan⟩ := ObservedSteps.exec_of_loaded otherFetch otherExec
      obtain ⟨endPC,endSP,data⟩ := rule i List.mem_cons_self s live
      obtain ⟨otherPC,otherSP,otherData⟩ := rule i List.mem_cons_self t otherLive
      rw [ran] at endPC endSP
      rw [otherRan] at otherPC otherSP
      have topPC : mid.rip = next.rip := by rw [endPC,otherPC,pc]
      have topSP := endSP.trans (sp.trans otherSP.symm)
      have sameData := Option.some.inj (accessed.symm.trans (data.trans (otherData.symm.trans otherAccess)))
      obtain ⟨later,lastPC,lastSP⟩ := ih rightTail (fun i hi => rule i (List.mem_cons_of_mem _ hi)) topPC topSP
      exact ⟨congrArg₂ List.cons (Event.eq_of_public pc topPC sp topSP sameData) later,lastPC,lastSP⟩

end Crypto.X86_64.SHA
