import Proofs.X86_64.FieldReplay
import Proofs.HMACSHA256.X86Scheduling
import Proofs.X86_64.PlatformFrame

namespace Crypto.X86_64.Linked

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded fetch_agrees)

variable {Image : Type}

/-- Exact code placement and instruction semantics for a finite set of linked images. -/
structure Family (Image : Type) where
  bytes : Image → List (Array UInt8)
  address : Image → Val
  decoder : Image → Array UInt8 → Option Instr
  form : Image → Instr → Prop
  observes : Image → Cpu → Instr → Option (List DataAccess)
  observes_overlay : ∀ r s m i, observes r {s with mem := m} i = observes r s i
  memory_effect : ∀ {r i} (_kind : form r i) (s : Cpu) (other : Mem) (data : List DataAccess),
    s.ms = none → observes r s i = some data → ReadsAgree data s.mem other →
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := other} = {step i s with mem := effect.apply other}
  platform : ∀ {r i}, form r i → ∀ s : Cpu, s.ms = none → platformState (step i s) = platformState s

structure CodeAuthority (bytes : List (Array UInt8)) (base : Val) (access : Authority) : Prop where
  code : ∀ j < byteLength bytes,
    canonical (base + BitVec.ofNat 64 j) = true ∧ access.executable (base + BitVec.ofNat 64 j)
  separate : ∀ p, access.executable p → ¬access.writable p

inductive LinkedReplay (family : Family Image) (authority : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay family authority s [] s
  | step {s t : Cpu} {r : Image} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : FieldReplay.fetch (family.decoder r) (family.bytes r) (family.address r) s = some i)
      (form : family.form r i) (observed : family.observes r s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedReplay family authority (X86.step i s) events t) :
      LinkedReplay family authority s ((s.rip, i, data) :: events) t

theorem LinkedReplay.append {family : Family Image} {authority : Authority} {s t u : Cpu}
    {a b : List Event} (one : LinkedReplay family authority s a t)
    (other : LinkedReplay family authority t b u) : LinkedReplay family authority s (a ++ b) u := by
  induction one with
  | nil => exact other
  | step live fetched form observed grants _ ih => exact .step live fetched form observed grants (ih other)

theorem LinkedReplay.keeps_platform {family : Family Image} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay family authority s events t) :
    platformState t = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (family.platform form _ live)

theorem LinkedReplay.keeps_code {family : Family Image} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay family authority s events t)
    {bytes : List (Array UInt8)} {address : Val} (entry : CodeAuthority bytes address authority)
    (loadedBefore : loaded bytes address s) : loaded bytes address t := by
  induction run with
  | nil => exact loadedBefore
  | @step s t r i events data live _ form observed grants _ ih =>
    apply ih
    obtain ⟨effect, touch, memory, _⟩ := family.memory_effect form s s.mem data live observed (fun _ _ => rfl)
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

theorem LinkedReplay.keeps_unwritable {family : Family Image} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay family authority s events t)
    (p : Val) (readonly : ¬authority.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t r i trace data live _ form observed grants _ ih =>
    obtain ⟨effect, touch, memory, _⟩ := family.memory_effect form s s.mem data live observed (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨a, present, writes, witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 a present p witness).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ unstored)

theorem LinkedReplay.borrowed_accesses {family : Family Image} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay family authority s events t)
    {scope : BorrowScope} (grant : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ _ allowed _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact authorized_event grant (fun p hit => (allowed.1 p hit).2)
        (fun a member p hit => (allowed.2 a member p hit).2)
    · exact ih e later

inductive LinkedSchedule (family : Family Image) (authority : Authority)
    {scope : BorrowScope} (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : LinkedSchedule family authority env tick s [] s
  | step {tick : Nat} {s t : Cpu} {r : Image} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : FieldReplay.fetch (family.decoder r) (family.bytes r) (family.address r) {s with mem := env.memory tick s} = some i)
      (form : family.form r i) (observed : family.observes r s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedSchedule family authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events t) :
      LinkedSchedule family authority env tick s ((s.rip, i, data) :: events) t

theorem LinkedReplay.scheduled {family : Family Image} {authority : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay family authority s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope authority)
    (image : ∀ r : Image, ∀ j < byteLength (family.bytes r),
      scope.protected (family.address r + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule family authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t r i events data live fetched form observed grants _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a location p h => (grants.2 a location p h).2)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := family.memory_effect form s incoming data live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees (decoder := family.decoder r) before (image r)).trans fetched
    have observed' : family.observes r current i = some data := by rw [family.observes_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change LinkedSchedule family authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

end Crypto.X86_64.Linked
