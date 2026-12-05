import Proofs.BlsFpPow.X86Seed
import Proofs.BlsFpPow.X86DigitBranch

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope CallAccess KeepsBorrowed)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event MemoryEffect ObservedByte ReadsAgree ReportedAccess Environment)
open Crypto.X86_64.FieldReplay (fetch fetch_agrees)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength)

inductive WrapperForm (i : Instr) : Prop where
  | ordinary (form : Crypto.X25519.Invert.X86_64.LinkedForm i)
  | scale (same : i = scaleIndex)

def accesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  Crypto.Poly1305.X86_64.localAccesses s i

set_option maxRecDepth 14000 in
theorem WrapperForm.memory_effect {i : Instr} (form : WrapperForm i) (s : Cpu) (other : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : accesses s i = some data)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | ordinary form => exact form.memory_effect s other data live observed reads
  | scale same =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [scaleIndex, step, Cpu.stopped, live, Op.lockIllegal,
        Flags.shiftCount, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Value.trunc_q, Value.writeView_q, MemoryEffect.apply]

inductive WrapperReplay (base : Val) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : WrapperReplay base a s [] s
  | step {s out : Cpu} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : fetch decodeChunk x86Instructions base s = some i)
      (form : WrapperForm i) (observed : accesses s i = some data) (grants : PermittedAccesses a s i data)
      (rest : WrapperReplay base a (X86.step i s) events out) : WrapperReplay base a s ((s.rip, i, data) :: events) out

theorem WrapperReplay.append {base : Val} {a : Authority} {s t out : Cpu} {head tail : List Event}
    (before : WrapperReplay base a s head t) (after : WrapperReplay base a t tail out) :
    WrapperReplay base a s (head ++ tail) out := by
  induction before with
  | nil => exact after
  | step live fetched form seen allowed _ ih => exact .step live fetched form seen allowed (ih after)

theorem WrapperReplay.borrowed {base : Val} {a : Authority} {s t : Cpu} {seen : List Event}
    (walk : WrapperReplay base a s seen t) {scope : BorrowScope} (rights : ScopedAuthority scope a) :
    ∀ e ∈ seen, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction walk with
  | nil => simp
  | step _ _ _ _ allowed _ ih =>
    intro e found
    rcases List.mem_cons.mp found with rfl | later
    · exact authorized_event rights (fun p hit => (allowed.1 p hit).2)
        (fun a member p hit => (allowed.2 a member p hit).2)
    · exact ih e later


inductive WrapperSchedule (base : Val) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : WrapperSchedule base a env tick s [] s
  | step {tick : Nat} {s out : Cpu} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : fetch decodeChunk x86Instructions base {s with mem := env.memory tick s} = some i)
      (form : WrapperForm i) (observed : accesses s i = some data) (grants : PermittedAccesses a s i data)
      (rest : WrapperSchedule base a env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events out) :
      WrapperSchedule base a env tick s ((s.rip, i, data) :: events) out

theorem WrapperReplay.scheduled {base : Val} {a : Authority} {s t : Cpu} {seen : List Event}
    (walk : WrapperReplay base a s seen t) {scope : BorrowScope} (env : Environment scope)
    (rights : ScopedAuthority scope a) (image : ∀ j < byteLength x86Instructions, scope.protected (base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, WrapperSchedule base a env tick {s with mem := m} seen {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction walk generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t i events data live fetched form observed grants _ ih =>
    let current := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a member p h => (grants.2 a member p h).2)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, state⟩ := form.memory_effect s incoming data live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, steps, held⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before image).trans fetched
    have observed' : accesses current i = some data := by
      change Crypto.Poly1305.X86_64.localAccesses {s with mem := m} i = _
      rw [Crypto.Poly1305.X86_64.localAccesses_overlay]
      exact observed
    exact ⟨out, .step live atSite form observed' grants (by rw [state]; exact steps), held⟩

theorem WrapperReplay.keeps_unwritable {base : Val} {a : Authority} {s t : Cpu} {seen : List Event}
    (walk : WrapperReplay base a s seen t) (p : Val) (unwritable : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction walk with
  | nil => rfl
  | @step s t i events data live _ form observed grants _ ih =>
    obtain ⟨effect, touch, memory, _⟩ := form.memory_effect s s.mem data live observed (fun _ _ => rfl)
    have away : ¬effect.touches p := by
      intro read
      obtain ⟨access, present, writes, within⟩ := touch p read
      exact unwritable (by simpa [writes] using (grants.2 access present p within).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ away)

end Crypto.BlsFpPow.X86_64
