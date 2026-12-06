import Proofs.Ed25519FePow.X86Entry
import Proofs.Ed25519PublicKey.X86LinkedEffects

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Environment Event ObservedByte ReadsAgree ReportedAccess platformState)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (MachineSeedCallView seedCall)
open Crypto.Ed25519.PublicKey.X86_64 (LinkedForm FieldPath fieldImage pointDecode)

inductive Routine
  | wrapper
  | multiplier

def Routine.bytes : Routine → List (Array UInt8)
  | .wrapper => powerImage
  | .multiplier => fieldImage .mul

def Routine.address (base : Val) : Routine → Val
  | .wrapper => base
  | .multiplier => base + 368#64

def Routine.fetch (base : Val) (r : Routine) (s : Cpu) : Option Instr :=
  match r with
  | .wrapper => Crypto.X86_64.FieldReplay.fetch pointDecode powerImage base s
  | .multiplier => Crypto.Poly1305.X86_64.fetch (fieldImage .mul) (base + 368#64) s

inductive LinkedReplay (base : Val) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay base auth s [] s
  | step {s out i data events} (routine : Routine) :
    routine.fetch base s = some i → LinkedForm s i data →
    PermittedAccesses auth s i data →
    LinkedReplay base auth (X86.step i s) events out →
    LinkedReplay base auth s ((s.rip, i, data) :: events) out

def LinkedPath (base : Val) (auth : Authority) (s out : Cpu) : Prop :=
  ∃ events, LinkedReplay base auth s events out

theorem LinkedReplay.append {base auth s t out first second}
    (a : LinkedReplay base auth s first t) (b : LinkedReplay base auth t second out) :
    LinkedReplay base auth s (first ++ second) out := by
  induction a with
  | nil => exact b
  | step routine fetch form access _ ih => exact .step routine fetch form access (ih b)

theorem LinkedPath.trans {base auth s t out} (a : LinkedPath base auth s t) (b : LinkedPath base auth t out) :
    LinkedPath base auth s out := by
  obtain ⟨_, first⟩ := a
  obtain ⟨_, second⟩ := b
  exact ⟨_, first.append second⟩

theorem LinkedReplay.from_scalar {base auth s out code events}
    (path : Crypto.X86_64.FieldReplay.Replay pointDecode powerImage base auth s code events out) :
    LinkedReplay base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live found form observed grants _ ih =>
    exact .step .wrapper found (.scalar live form observed) grants ih

theorem PowerPath.linked {base auth s out} (path : PowerPath base auth s out) : LinkedPath base auth s out := by
  induction path with
  | fragment p =>
    obtain ⟨_, _, trace⟩ := p
    exact ⟨_, LinkedReplay.from_scalar trace⟩
  | control live found form grants => exact ⟨_, .step .wrapper found (.control live form) grants (.nil _)⟩
  | trans _ _ p q => exact p.trans q

theorem LinkedPath.from_call {base auth s disp}
    (view : MachineSeedCallView pointDecode powerImage base auth s (X86.step (seedCall disp) s) disp) :
    LinkedPath base auth s (X86.step (seedCall disp) s) :=
  ⟨_, .step .wrapper view.fetched (.direct disp view.live) view.grant (.nil _)⟩

theorem LinkedReplay.from_multiplier {base auth s out code events}
    (trace : Crypto.Poly1305.X86_64.Replay (fieldImage .mul) (base + 368#64) auth s code events out) :
    LinkedReplay base auth s events out := by
  induction trace with
  | nil => exact .nil _
  | step live found form observed grants _ ih =>
    exact .step .multiplier found (.multiply live form observed) grants ih

theorem LinkedPath.from_multiplier {base auth s out} (path : FieldPath .mul (base + 368#64) auth s out) :
    LinkedPath base auth s out := by
  obtain ⟨events, trace⟩ := path
  exact ⟨events, LinkedReplay.from_multiplier trace⟩

theorem LinkedReplay.keeps_text {base auth s t events image address}
    (path : LinkedReplay base auth s events t) (text : loaded image address s)
    (code : CodeAuthority image address auth) : loaded image address t := by
  induction path with
  | nil => exact text
  | @step s out i data events routine found form granted rest ih =>
    apply ih
    intro j inside
    let p := address + BitVec.ofNat 64 j
    obtain ⟨effect, footprint, memory, _⟩ := form.effects.2 s.mem (fun _ _ => rfl)
    have noWrite (hit : effect.touches p) : False := by
      obtain ⟨a, present, writes, seen⟩ := footprint p hit
      exact code.separate p (code.code j inside).2 (by simpa [writes] using (granted.2 a present p seen).2)
    change UInt8.ofBitVec ((X86.step i s).mem.read p) = _
    rw [memory, effect.frame _ _ noWrite]
    exact text j inside

theorem LinkedReplay.frame {base auth s t events} (path : LinkedReplay base auth s events t) (p : Val)
    (outside : ∀ e ∈ events, ¬ObservedByte e.2.2 true p) : t.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step s out i data events routine fetched form granted rest ih =>
    obtain ⟨effect, footprint, memory, _⟩ := form.effects.2 s.mem (fun _ _ => rfl)
    have preserve : (X86.step i s).mem.read p = s.mem.read p := by
      rw [memory]
      exact effect.frame s.mem p (fun hit => outside _ List.mem_cons_self (footprint p hit))
    exact (ih (fun e seen => outside e (List.mem_cons_of_mem _ seen))).trans preserve

theorem LinkedReplay.keeps_unwritable {base auth s t events} (path : LinkedReplay base auth s events t)
    (p : Val) (outside : ¬auth.writable p) : t.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | step _ _ form granted _ ih =>
    obtain ⟨effect, footprint, memory, _⟩ := form.effects.2 _ (fun _ _ => rfl)
    have noStore (hit : effect.touches p) : False := by
      obtain ⟨a, present, writes, byte⟩ := footprint p hit
      exact outside (by simpa [writes] using (granted.2 a present p byte).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ noStore)

theorem LinkedReplay.weaken {base auth other s t events} (path : LinkedReplay base auth s events t)
    (write : ∀ p, auth.writable p → other.writable p)
    (read : ∀ p, auth.readable p → other.readable p)
    (exec : ∀ p, auth.executable p → other.executable p) : LinkedReplay base other s events t := by
  induction path with
  | nil => exact .nil _
  | step routine fetched form granted _ ih =>
    refine .step routine fetched form ⟨fun p h => ⟨(granted.1 p h).1, exec _ (granted.1 p h).2⟩, ?_⟩ ih
    intro a ha p hp
    have proof := granted.2 a ha p hp
    refine ⟨proof.1, ?_⟩
    cases q : a.write
    · exact read _ (by simpa [q] using proof.2)
    · exact write _ (by simpa [q] using proof.2)

private theorem fetch_overlay {base : Val} {routine : Routine} {s : Cpu} {m : Mem} {scope : BorrowScope}
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (owned : ∀ j < Crypto.Keccak256.byteLength routine.bytes,
      scope.protected (routine.address base + BitVec.ofNat 64 j)) :
    routine.fetch base {s with mem := m} = routine.fetch base s := by
  cases routine
  · exact Crypto.X86_64.FieldReplay.fetch_agrees agree owned
  · exact Crypto.Poly1305.X86_64.fetch_agrees agree owned

private theorem entitled {scope auth s i data}
    (rights : ScopedAuthority scope auth) (permission : PermittedAccesses auth s i data) :
    CallAccess scope (ReportedAccess s.rip i data) :=
  authorized_event (event := (s.rip, i, data)) rights (fun p hit => (permission.1 p hit).2)
    (fun a seen p hit => (permission.2 a seen p hit).2)

theorem LinkedReplay.borrowed {base auth s t events scope}
    (path : LinkedReplay base auth s events t) (rights : ScopedAuthority scope auth) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | step _ _ _ granted _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact entitled rights granted
    · exact ih e later

theorem LinkedReplay.platform {base auth s t events} (path : LinkedReplay base auth s events t) :
    platformState t = platformState s := by
  induction path with
  | nil => rfl
  | step _ _ form _ _ later => exact later.trans form.effects.1

inductive LinkedSchedule (base : Val) (auth : Authority) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : LinkedSchedule base auth env tick s [] s
  | step {tick s out i data events} (routine : Routine) :
    routine.fetch base {s with mem := env.memory tick s} = some i →
    LinkedForm {s with mem := env.memory tick s} i data →
    PermittedAccesses auth s i data →
    ¬DataRace (ReportedAccess s.rip i data) (env.event tick s) →
    LinkedSchedule base auth env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events out →
    LinkedSchedule base auth env tick s ((s.rip, i, data) :: events) out

theorem LinkedReplay.scheduled {base auth s out events scope}
    (path : LinkedReplay base auth s events out) (rights : ScopedAuthority scope auth)
    (code : ∀ (routine : Routine) j, j < Crypto.Keccak256.byteLength routine.bytes →
      scope.protected (routine.address base + BitVec.ofNat 64 j))
    (env : Environment scope) (tick : Nat) (m : Mem) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ memory, LinkedSchedule base auth env tick {s with mem := m} events {out with mem := memory} ∧
      KeepsBorrowed scope out.mem.read memory.read := by
  induction path generalizing tick m with
  | nil => exact ⟨m, .nil _ _, held⟩
  | @step s out i data events routine fetched form granted rest ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before := held.trans (env.keeps tick current)
    have access := entitled rights granted
    have reads : ReadsAgree data s.mem incoming := fun p hp => before p (access.1 p (.inr hp))
    obtain ⟨effect, _, serial, actual⟩ := form.effects.2 incoming reads
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [serial]
      exact effect.keeps before
    obtain ⟨final, replay, retained⟩ := ih (tick + 1) _ after
    have decode := (fetch_overlay (routine := routine) before (code routine)).trans fetched
    have safe := borrow_accesses_race_free _ _ _ access (env.permitted tick current)
    refine ⟨final, .step routine decode (form.withMemory incoming) granted safe ?_, retained⟩
    change LinkedSchedule base auth env (tick + 1) (X86.step i {s with mem := incoming}) events
      {out with mem := final}
    rw [actual]
    exact replay

end Crypto.Ed25519.FePow.X86_64
