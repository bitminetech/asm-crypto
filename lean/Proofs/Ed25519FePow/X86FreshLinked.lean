import Proofs.Ed25519FePow.X86FreshControl
import Proofs.X25519Invert.X86Linked

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (localAccesses localAccesses_overlay CodeAuthority loaded Replay)
open Crypto.X86_64.FieldReplay (fetch fetch_agrees)
open Crypto.Ed25519.FeMul.X86_64 (instructions) in
abbrev childInstructions := instructions

inductive Fetched (base : Val) (s : Cpu) (i : Instr) : Prop where
  | wrapper (found : fetch powerDecode instructions base s = some i)
  | multiply (found : Crypto.Poly1305.X86_64.fetch childInstructions
      (base + BitVec.ofNat 64 multiplierOffset) s = some i)

private theorem Fetched.overlay {base : Val} {s : Cpu} {i : Instr} (fetched : Fetched base s i)
    {scope : BorrowScope} {m : Mem} (same : KeepsBorrowed scope s.mem.read m.read)
    (caller : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (callee : ∀ j < byteLength childInstructions,
      scope.protected (base + BitVec.ofNat 64 multiplierOffset + BitVec.ofNat 64 j)) :
    Fetched base {s with mem := m} i := by
  cases fetched with
  | multiply found => exact .multiply ((Crypto.Poly1305.X86_64.fetch_agrees same callee).trans found)
  | wrapper found => exact .wrapper ((fetch_agrees same caller).trans found)

inductive LinkedForm (i : Instr) : Prop where
  | ordinary (form : Crypto.X25519.Invert.X86_64.LinkedForm i)
  | selectLimb (same : i = powerLimbSelect)
  | branch (cond : Cc) (disp : Val) (len : Nat) (same : i = ⟨.jcc cond disp, len⟩)
  | jump (same : i = powerProductJoin)

theorem LinkedForm.memory_effect {i : Instr} (form : LinkedForm i) (s : Cpu) (other : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : localAccesses s i = some data)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | ordinary form => exact form.memory_effect s other data live observed reads
  | selectLimb same =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [powerLimbSelect, step, Cpu.stopped, live, Op.lockIllegal,
        Flags.shiftCount, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Value.trunc_q, Value.writeView_q, MemoryEffect.apply]
  | branch cond disp len same =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, MemoryEffect.apply]
    all_goals
      by_cases taken : cond.eval s.flags = true <;>
        by_cases target : canonical (s.rip + BitVec.ofNat 64 len + disp) = true <;>
          simp [taken, target]
  | jump same =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [powerProductJoin, step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, MemoryEffect.apply]
    all_goals by_cases target : canonical (s.rip + 2#64 + 40#64) = true <;> simp [target]

inductive LinkedReplay (base : Val) (authority : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay base authority s [] s
  | step {s t : Cpu} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : Fetched base s i)
      (form : LinkedForm i) (observed : localAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedReplay base authority (X86.step i s) events t) :
      LinkedReplay base authority s ((s.rip, i, data) :: events) t

theorem of_multiply {base : Val} {authority : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay childInstructions (base + BitVec.ofNat 64 multiplierOffset) authority s ops events t) :
    LinkedReplay base authority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih => exact .step live (.multiply fetched) (.ordinary (.localInstruction form)) observed grants ih

theorem LinkedReplay.append {base : Val} {authority : Authority} {s t u : Cpu}
    {a b : List Event} (one : LinkedReplay base authority s a t)
    (other : LinkedReplay base authority t b u) : LinkedReplay base authority s (a ++ b) u := by
  induction one with
  | nil => exact other
  | step live fetched form observed grants _ ih => exact .step live fetched form observed grants (ih other)

theorem LinkedReplay.keeps_code {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t)
    {bytes : List (Array UInt8)} {address : Val} (entry : CodeAuthority bytes address authority)
    (loadedBefore : loaded bytes address s) : loaded bytes address t := by
  induction run with
  | nil => exact loadedBefore
  | @step s t i events data live _ form observed grants _ ih =>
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
  | @step s t i trace data live _ form observed grants _ ih =>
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
  | step {tick : Nat} {s t : Cpu} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : Fetched base {s with mem := env.memory tick s} i)
      (form : LinkedForm i) (observed : localAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedSchedule base authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events t) :
      LinkedSchedule base authority env tick s ((s.rip, i, data) :: events) t

theorem LinkedReplay.scheduled {base : Val} {authority : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay base authority s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope authority)
    (callerHeld : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (calleeHeld : ∀ j < byteLength childInstructions,
      scope.protected (base + BitVec.ofNat 64 multiplierOffset + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t i events data live fetched form observed grants _ ih =>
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
    have atSite := fetched.overlay before callerHeld calleeHeld
    have observed' : localAccesses current i = some data := by rw [localAccesses_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change LinkedSchedule base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

end Crypto.Ed25519.FePow.X86_64
