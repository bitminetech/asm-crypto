import Proofs.BlsG1Neg.X86FinalCoordinates
import Proofs.BlsFpNeg.X86StandardActualPath
import Proofs.Poly1305.X86Fragments
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsG1Neg.X86Profiles

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess platformState)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses localAccesses_overlay local_memory_effect)
open Crypto.X86_64.FieldReplay (loaded fetch fetch_agrees Replay)

inductive Image
  | wrapper | callee

def Image.bytes (accelerated : Bool) : Image → List (Array UInt8)
  | .wrapper => image accelerated
  | .callee => Crypto.BlsFpNeg.StandardImage.x86Instructions

def Image.address (accelerated : Bool) (base : Val) : Image → Val
  | .wrapper => base
  | .callee => childBase accelerated base

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => Crypto.X25519.Add.X86_64.decodeChunk
  | .callee => Crypto.BlsFpNeg.X86_64.Standard.decodeChunk

def wrapper_form {i : Instr} (checked : (Crypto.Poly1305.X86_64.scalarShape i.op).isSome = true) : LocalForm i := by
  obtain ⟨⟨form, eq⟩, _⟩ := Option.isSome_iff_exists.mp checked
  exact .scalar ⟨form, eq⟩

structure CodeAuthority (bytes : List (Array UInt8)) (base : Val) (access : Authority) : Prop where
  code : ∀ j < byteLength bytes,
    canonical (base + BitVec.ofNat 64 j) = true ∧ access.executable (base + BitVec.ofNat 64 j)
  separate : ∀ p, access.executable p → ¬access.writable p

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

inductive LinkedReplay (accelerated : Bool) (base : Val) (authority : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay accelerated base authority s [] s
  | step {s t : Cpu} {r : Image} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : fetch r.decoder (r.bytes accelerated) (Image.address accelerated base r) s = some i)
      (form : LinkedForm i) (observed : localAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedReplay accelerated base authority (X86.step i s) events t) :
      LinkedReplay accelerated base authority s ((s.rip, i, data) :: events) t

theorem Replay.linked {accelerated : Bool} {base : Val} {r : Image} {authority : Authority}
    {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay r.decoder (r.bytes accelerated) (Image.address accelerated base r) authority s ops events t) : LinkedReplay accelerated base authority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih => exact .step (r := r) live fetched (.localInstruction form) observed grants ih

theorem LinkedReplay.append {accelerated : Bool} {base : Val} {authority : Authority} {s t u : Cpu}
    {a b : List Event} (one : LinkedReplay accelerated base authority s a t)
    (other : LinkedReplay accelerated base authority t b u) : LinkedReplay accelerated base authority s (a ++ b) u := by
  induction one with
  | nil => exact other
  | step live fetched form observed grants _ ih => exact .step live fetched form observed grants (ih other)

private theorem LinkedForm.platform {i : Instr} (form : LinkedForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | localInstruction localForm => exact localForm.platform s live
  | directCall disp shape =>
    subst i
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live target]
      rfl
    · simp [X86.step, Cpu.stopped, live, Cpu.halt, target, platformState]

theorem LinkedReplay.keeps_platform {accelerated : Bool} {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay accelerated base authority s events t) :
    platformState t = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (form.platform _ live)

theorem LinkedReplay.keeps_code {accelerated : Bool} {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay accelerated base authority s events t)
    {bytes : List (Array UInt8)} {address : Val} (entry : CodeAuthority bytes address authority)
    (loadedBefore : loaded bytes address s) : loaded bytes address t := by
  induction run with
  | nil => exact loadedBefore
  | @step s t r i events data live _ form observed grants _ ih =>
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

theorem LinkedReplay.keeps_unwritable {accelerated : Bool} {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay accelerated base authority s events t)
    (p : Val) (readonly : ¬authority.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t r i trace data live _ form observed grants _ ih =>
    obtain ⟨effect, touch, memory, _⟩ := form.memory_effect s s.mem data live observed (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨a, present, writes, witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 a present p witness).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ unstored)

theorem LinkedReplay.borrowed_accesses {accelerated : Bool} {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay accelerated base authority s events t)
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

theorem LinkedReplay.weaken {accelerated : Bool} {base : Val} {inner outer : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay accelerated base inner s events t)
    (subset : Crypto.BlsFp6Mul.X86_64.Subset inner outer) :
    LinkedReplay accelerated base outer s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (Crypto.BlsFp6Mul.X86_64.permits_weaken subset grants) ih

inductive LinkedSchedule (accelerated : Bool) (base : Val) (authority : Authority)
    {scope : BorrowScope} (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : LinkedSchedule accelerated base authority env tick s [] s
  | step {tick : Nat} {s t : Cpu} {r : Image} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : fetch r.decoder (r.bytes accelerated) (Image.address accelerated base r) {s with mem := env.memory tick s} = some i)
      (form : LinkedForm i) (observed : localAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedSchedule accelerated base authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events t) :
      LinkedSchedule accelerated base authority env tick s ((s.rip, i, data) :: events) t

theorem LinkedReplay.scheduled {accelerated : Bool} {base : Val} {authority : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay accelerated base authority s events t)
    {scope : BorrowScope} (env : Environment scope)
    (owned : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (image : ∀ r : Image, ∀ j < byteLength (r.bytes accelerated),
      scope.protected (Image.address accelerated base r + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule accelerated base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t r i events data live fetched form observed grants _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have access := owned _ (List.mem_cons_self ..)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (access.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := form.memory_effect s incoming data live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (fun e hit => owned e (List.mem_cons_of_mem _ hit)) (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before (image r)).trans fetched
    have observed' : localAccesses current i = some data := by rw [localAccesses_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change LinkedSchedule accelerated base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

end Crypto.BlsG1Neg.X86Profiles
