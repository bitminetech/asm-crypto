import Proofs.Ed25519PointDouble.X86Call
import Proofs.Ed25519PointEncode.X86NativeReplay

namespace Crypto.Ed25519.PointDouble.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses authorized_event)

inductive NativeFetch (base : Val) (s : Cpu) (i : Instr) : Prop where
  | returning (atSite : Crypto.Poly1305.X86_64.fetch instructions base s = some i)
  | wrapper (atSite : Crypto.X86_64.FieldReplay.fetch Crypto.SHA512Block.X86_64.seedDecode instructions base s = some i)
  | child (op : Operation) (atSite : Crypto.Poly1305.X86_64.fetch (childBytes op) (childBase base op) s = some i)
  | add (atSite : Crypto.Ed25519.Add.X86_64.fetch (childBytes .add) (childBase base .add) s = some i)
  | sub (atSite : Crypto.X25519.Add.X86_64.fetch (childBytes .sub) (childBase base .sub) s = some i)

theorem NativeFetch.overlay {base : Val} (c : Invocation base) {s : Cpu} {i : Instr} {m : Mem}
    (fetched : NativeFetch base s i) (same : KeepsBorrowed (borrow base c.cpu) s.mem.read m.read) :
    NativeFetch base {s with mem := m} i := by
  have wrapper (j : Nat) (fit : j < byteLength instructions) :
      (borrow base c.cpu).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inl (caller_region_contains_offset _ c.wrapperFits j fit))
  have child (op : Operation) (j : Nat) (fit : j < byteLength (childBytes op)) :
      (borrow base c.cpu).protected (childBase base op + BitVec.ofNat 64 j) :=
    .inl (.inr (.inl ⟨op, caller_region_contains_offset _ (c.childFits op) j fit⟩))
  cases fetched with
  | returning h => exact .returning ((Crypto.Poly1305.X86_64.fetch_agrees same wrapper).trans h)
  | wrapper h => exact .wrapper ((Crypto.X86_64.FieldReplay.fetch_agrees same wrapper).trans h)
  | child op h => exact .child op ((Crypto.Poly1305.X86_64.fetch_agrees same (child op)).trans h)
  | add h => exact .add ((Crypto.Ed25519.Add.X86_64.fetch_agrees same (child .add)).trans h)
  | sub h => exact .sub ((Crypto.X25519.Add.X86_64.fetch_agrees same (child .sub)).trans h)

inductive NativeForm (s : Cpu) (i : Instr) (data : List DataAccess) : Prop where
  | standard (form : Crypto.Ed25519.FePow.X86_64.LinkedForm i)
      (observed : Crypto.Poly1305.X86_64.localAccesses s i = some data)
  | seed (form : Crypto.BlsFpNeg.X86_64.LocalForm i)
      (observed : Crypto.BlsFpNeg.X86_64.localAccesses s i = some data)

theorem NativeForm.overlay {s : Cpu} {i : Instr} {data : List DataAccess} {m : Mem}
    (h : NativeForm s i data) : NativeForm {s with mem := m} i data := by
  cases h with
  | standard form seen => exact .standard form ((Crypto.Poly1305.X86_64.localAccesses_overlay ..).trans seen)
  | seed form seen => exact .seed form ((Crypto.BlsFpNeg.X86_64.localAccesses_overlay ..).trans seen)

theorem NativeForm.memory {s : Cpu} {i : Instr} {data : List DataAccess} (h : NativeForm s i data)
    (m : Mem) (live : s.ms = none) (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases h with
  | standard form seen => exact form.memory_effect s m data live seen reads
  | seed form seen => exact Crypto.BlsFpNeg.X86_64.local_memory_effect i s m data form live seen reads

inductive NativePath (base : Val) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : NativePath base auth s [] s
  | step {s out : Cpu} {i : Instr} {data : List DataAccess} {rest : List Event}
      (live : s.ms = none) (fetched : NativeFetch base s i) (form : NativeForm s i data)
      (rights : PermittedAccesses auth s i data) (tail : NativePath base auth (X86.step i s) rest out) :
      NativePath base auth s ((s.rip, i, data) :: rest) out

theorem NativePath.append {base : Val} {auth : Authority} {s t out : Cpu} {a b : List Event}
    (front : NativePath base auth s a t) (back : NativePath base auth t b out) :
    NativePath base auth s (a ++ b) out := by
  induction front with
  | nil => exact back
  | step live fetch form rights _ ih => exact .step live fetch form rights (ih back)

theorem NativePath.accesses {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out) {scope : BorrowScope}
    (scopeRights : Crypto.HMACSHA256.X86_64.ScopedAuthority scope auth) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | step live fetch form rights tail ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | later
    · exact authorized_event scopeRights (fun p bytes => (rights.1 p bytes).2)
        (fun a member p hit => (rights.2 a member p hit).2)
    · exact ih e later

theorem NativePath.keeps {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out) (p : Val)
    (apart : ∀ e ∈ events, ¬ ObservedByte e.2.2 true p) : out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step before out i data rest live fetch form rights tail ih =>
    obtain ⟨patch, touches, after, _⟩ := form.memory before.mem live (fun _ _ => rfl)
    have front := patch.frame before.mem p (fun hit => apart _ List.mem_cons_self (touches p hit))
    exact (ih (fun e found => apart e (List.mem_cons_of_mem _ found))).trans (after ▸ front)

theorem NativePath.platform {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out) :
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState s := by
  induction path with
  | nil => rfl
  | step live _ form _ _ ih =>
    exact ih.trans (by
      cases form with
      | standard f _ => exact f.platform _ live
      | seed f _ => exact f.platform _ live
)

inductive ScheduledPath (base : Val) {scope : BorrowScope} (auth : Authority) (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath base auth env tick s [] s
  | step {tick : Nat} {s out : Cpu} {i : Instr} {data : List DataAccess} {rest : List Event}
      (live : s.ms = none) (fetched : NativeFetch base {s with mem := env.memory tick s} i)
      (form : NativeForm s i data) (rights : PermittedAccesses auth s i data)
      (tail : ScheduledPath base auth env (tick + 1) (X86.step i {s with mem := env.memory tick s}) rest out) :
      ScheduledPath base auth env tick s ((s.rip, i, data) :: rest) out

theorem ScheduledPath.widen {base : Val} {scope : BorrowScope} {small ambient : Authority}
    {env : Environment scope} {tick : Nat} {s out : Cpu} {events : List Event}
    (path : ScheduledPath base small env tick s events out)
    (readable : ∀ p, small.readable p → ambient.readable p)
    (writable : ∀ p, small.writable p → ambient.writable p)
    (executable : ∀ p, small.executable p → ambient.executable p) :
    ScheduledPath base ambient env tick s events out := by
  induction path with
  | nil => exact .nil _ _
  | step live fetched form rights _ ih =>
    refine .step live fetched form ⟨fun p h => ⟨(rights.1 p h).1, executable p (rights.1 p h).2⟩, ?_⟩ ih
    intro a present p hit
    obtain ⟨address, grant⟩ := rights.2 a present p hit
    refine ⟨address, ?_⟩
    by_cases writing : a.write = true
    · simpa only [if_pos writing] using writable p (by simpa only [if_pos writing] using grant)
    · simpa only [if_neg writing] using readable p (by simpa only [if_neg writing] using grant)

theorem NativePath.scheduled {base : Val} (c : Invocation base) {s out : Cpu} {events : List Event}
    (path : NativePath base c.auth s events out)
    (scopeRights : Crypto.HMACSHA256.X86_64.ScopedAuthority (borrow base c.cpu) c.auth)
    (env : Environment (borrow base c.cpu))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed (borrow base c.cpu) s.mem.read m.read) :
    ∃ result, ScheduledPath base c.auth env tick {s with mem := m} events {out with mem := result} ∧
      KeepsBorrowed (borrow base c.cpu) out.mem.read result.read := by
  induction path generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s out i data rest live fetched form rights tail ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed (borrow base c.cpu) s.mem.read incoming.read :=
      same.trans (env.keeps tick current)
    have owned : CallAccess (borrow base c.cpu) (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) scopeRights (fun p h => (rights.1 p h).2)
        (fun a present p h => (rights.2 a present p h).2)
    obtain ⟨effect, _, memory, stepState⟩ := form.memory incoming live (fun p h => before p (owned.1 p (.inr h)))
    have after : KeepsBorrowed (borrow base c.cpu) (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨result, ran, kept⟩ := ih (tick + 1) (effect.apply incoming) after
    refine ⟨result, .step live (fetched.overlay c before) form.overlay rights ?_, kept⟩
    change ScheduledPath base c.auth env (tick + 1) (X86.step i {s with mem := incoming}) rest {out with mem := result}
    rwa [stepState]

open Crypto.Poly1305.X86_64 (Replay)
open Crypto.SHA512Block.X86_64
  (MachineSeedAccess MachineSeedReplay MachineSeedCallView seedDecode seedCall seedCallAccess blockObservation seedReplay_observed)

theorem NativePath.ofChild {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (op : Operation) (path : Replay (childBytes op) (childBase base op) auth s ops events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step live (.child op fetched) (.standard (.ordinary (.localInstruction form)) seen) grants ih

theorem NativePath.ofAdd {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Crypto.Ed25519.Add.X86_64.Replay (childBytes .add) (childBase base .add) auth s ops events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step live (.add fetched) (.standard (.ordinary (.localInstruction form)) seen) grants ih

theorem NativePath.ofSub {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Crypto.X25519.Add.X86_64.Replay (childBytes .sub) (childBase base .sub) auth s ops events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step live (.sub fetched) (.standard (.ordinary (.localInstruction form)) seen) grants ih

theorem NativePath.ofReturn {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Replay instructions base auth s ops events out) : NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step live (.returning fetched) (.standard (.ordinary (.localInstruction form)) seen) grants ih

theorem NativePath.ofSeed {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : MachineSeedReplay seedDecode instructions base auth s ops events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih => exact .step live (.wrapper fetched) (.seed form observed) grants ih

private theorem seedLength {base : Val} {auth : Authority} {s out : Cpu}
    {ops : List Instr} {events : List Event}
    (path : MachineSeedReplay seedDecode instructions base auth s ops events out) :
    events.length = ops.length := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem NativePath.ofSeedAccess {base : Val} {auth : Authority} {s : Cpu} {ops : List Instr}
    (path : MachineSeedAccess seedDecode instructions base auth s ops) :
    ∃ events, NativePath base auth s events (run ops s) ∧ events.length = ops.length ∧ events = blockObservation ops s := by
  have ran := seedReplay_observed path
  exact ⟨_, .ofSeed ran, seedLength ran, rfl⟩

theorem NativePath.ofDirect {base : Val} {auth : Authority} {s : Cpu} {disp : Val}
    (live : s.ms = none)
    (view : MachineSeedCallView seedDecode instructions base auth s (X86.step (seedCall disp) s) disp) :
    NativePath base auth s [(s.rip, seedCall disp, seedCallAccess s)] (X86.step (seedCall disp) s) :=
  .step live (.wrapper view.fetched) (.standard (.ordinary (.directCall disp rfl)) rfl) view.grant (.nil _)

end Crypto.Ed25519.PointDouble.X86_64
