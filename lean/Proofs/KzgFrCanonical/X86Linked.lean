import Proofs.KzgFrCanonical.X86Call
import Proofs.BlsFpNeg.X86Path
import Proofs.KzgFrMul.X86Replay
import Proofs.Poly1305.X86Fragments

namespace Crypto.Kzg.FrCanonical.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess platformState)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses localAccesses_overlay local_memory_effect)
open Crypto.X86_64.FieldReplay (loaded fetch fetch_agrees Replay)

inductive Image
  | wrapper | callee

abbrev wrapperDecoder := Crypto.X25519.Add.X86_64.decodeChunk

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .callee => Crypto.Kzg.FrMul.x86Instructions

def Image.address (base : Val) : Image → Val
  | .wrapper => base
  | .callee => multiplyBase base

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => wrapperDecoder
  | .callee => Crypto.Kzg.FrMul.X86_64.decodeChunk

def wrapper_form {i : Instr} (checked : (Crypto.Poly1305.X86_64.scalarShape i.op).isSome = true) : LocalForm i := by
  obtain ⟨⟨form, eq⟩, _⟩ := Option.isSome_iff_exists.mp checked
  exact .scalar ⟨form, eq⟩

structure CodeAuthority (bytes : List (Array UInt8)) (base : Val) (access : Authority) : Prop where
  code : ∀ j < byteLength bytes,
    canonical (base + BitVec.ofNat 64 j) = true ∧ access.executable (base + BitVec.ofNat 64 j)
  separate : ∀ p, access.executable p → ¬access.writable p

def Image.observes (r : Image) (s : Cpu) (op : Instr) : Option (List DataAccess) :=
  match r with
  | .wrapper => localAccesses s op
  | .callee => Crypto.Kzg.FrMul.X86_64.dataAccesses s op

theorem Image.observes_overlay (r : Image) (s : Cpu) (m : Mem) (i : Instr) :
    r.observes {s with mem := m} i = r.observes s i := by
  cases r
  · exact localAccesses_overlay _ _ _
  · exact Crypto.Kzg.FrMul.X86_64.local_accesses_overlay _ _ _

inductive LinkedForm : Image → Instr → Prop where
  | wrapper {i : Instr} (form : LocalForm i) : LinkedForm .wrapper i
  | multiply {i : Instr} (form : Crypto.Kzg.FrMul.X86_64.LocalForm i) : LinkedForm .callee i
  | directCall {i : Instr} (disp : Val) (form : i = ⟨.call (.rel disp), 5⟩) : LinkedForm .wrapper i

theorem LinkedForm.memory_effect {r : Image} {i : Instr} (form : LinkedForm r i) (s : Cpu) (other : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : r.observes s i = some data)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | wrapper shape => exact local_memory_effect i s other data shape live observed reads
  | multiply shape => exact Crypto.Kzg.FrMul.X86_64.memory_effect i s other data shape live observed reads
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

inductive LinkedReplay (base : Val) (authority : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay base authority s [] s
  | step {s t : Cpu} {r : Image} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : fetch r.decoder r.bytes (Image.address base r) s = some i)
      (form : LinkedForm r i) (observed : r.observes s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedReplay base authority (X86.step i s) events t) :
      LinkedReplay base authority s ((s.rip, i, data) :: events) t

theorem wrapper_linked {base : Val} {authority : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Replay wrapperDecoder x86Instructions base authority s ops events t) :
    LinkedReplay base authority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (r := .wrapper) live fetched (.wrapper form) observed grants ih

theorem multiply_linked {base : Val} {authority : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Crypto.Kzg.FrMul.X86_64.Replay (multiplyBase base) authority s ops events t) :
    LinkedReplay base authority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (r := .callee) live fetched (.multiply form) observed grants ih

theorem LinkedReplay.append {base : Val} {authority : Authority} {s t u : Cpu}
    {a b : List Event} (one : LinkedReplay base authority s a t)
    (other : LinkedReplay base authority t b u) : LinkedReplay base authority s (a ++ b) u := by
  induction one with
  | nil => exact other
  | step live fetched form observed grants _ ih => exact .step live fetched form observed grants (ih other)

theorem call_replay {base : Val} {authority : Authority}
    (s : Cpu) (site : s.rip = base + 45#64) (code : loaded x86Instructions base s)
    (live : s.ms = none) (target : canonical (multiplyBase base) = true)
    (grants : PermittedAccesses authority s call [⟨true, s.regs.get .rsp - 8#64, 8⟩]) :
    LinkedReplay base authority s [(s.rip, call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      {s with
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (continueAt base)
        regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
        rip := multiplyBase base} := by
  have site : s.rip = base + BitVec.ofNat 64 x86CallOffset := site
  have present := Crypto.X86_64.FieldReplay.fetch_loaded code site (by decide) call_decodes
  have effect := step_call s site live target
  rw [← effect]
  exact .step (r := .wrapper) live present (.directCall _ rfl) rfl grants (.nil _)

theorem LinkedForm.platform {r : Image} {i : Instr} (form : LinkedForm r i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | wrapper shape => exact shape.platform s live
  | multiply shape => exact shape.platform live
  | directCall disp shape =>
    subst i
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live target]
      rfl
    · simp [X86.step, Cpu.stopped, live, Cpu.halt, target, platformState]

theorem LinkedReplay.keeps_platform {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t) :
    platformState t = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (form.platform _ live)

theorem LinkedReplay.keeps_code {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t)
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

theorem LinkedReplay.keeps_unwritable {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t)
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

theorem LinkedReplay.borrowed_accesses {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t)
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

inductive LinkedSchedule (base : Val) (authority : Authority)
    {scope : BorrowScope} (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : LinkedSchedule base authority env tick s [] s
  | step {tick : Nat} {s t : Cpu} {r : Image} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : fetch r.decoder r.bytes (Image.address base r) {s with mem := env.memory tick s} = some i)
      (form : LinkedForm r i) (observed : r.observes s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedSchedule base authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events t) :
      LinkedSchedule base authority env tick s ((s.rip, i, data) :: events) t

theorem LinkedSchedule.originalAuthority {base : Val} {c : Invocation base}
    {env : Environment (scope base c.cpu)} {tick : Nat} {s t : Cpu} {events : List Event}
    (run : LinkedSchedule base c.serialAuthority env tick s events t) :
    LinkedSchedule base c.authority env tick s events t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetch form observed grants _ ih =>
    refine .step live fetch form observed ⟨?_, ?_⟩ ih
    · intro p code
      exact ⟨(grants.1 p code).1, (grants.1 p code).2.1⟩
    · intro a member p byte
      have g := grants.2 a member p byte
      refine ⟨g.1, ?_⟩
      cases writes : a.write
      · exact (show c.serialAuthority.readable p by
          simpa only [writes, Bool.false_eq_true, if_false] using g.2).1
      · exact (show c.serialAuthority.writable p by simpa only [writes, if_true] using g.2).1

theorem LinkedReplay.scheduled {base : Val} {authority : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay base authority s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope authority)
    (image : ∀ r : Image, ∀ j < byteLength r.bytes,
      scope.protected (Image.address base r + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule base authority env tick {s with mem := m} events {t with mem := out} ∧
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
    obtain ⟨effect, _, memory, stepState⟩ := form.memory_effect s incoming data live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before (image r)).trans fetched
    have observed' : r.observes current i = some data := by rw [Image.observes_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change LinkedSchedule base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

end Crypto.Kzg.FrCanonical.X86_64
