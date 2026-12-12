import Proofs.Ed25519PublicKey.X86QualifiedScope
import Proofs.Ed25519Expand.X86Trace
import Proofs.Ed25519PointMul.X86NativePath
import Proofs.Ed25519PointEncode.X86NativePath

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess ObservedByte MemoryEffect ReadsAgree)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def Contained.environment {child parent : BorrowScope} (inside : Contained child parent)
    (env : Environment parent) (offset : Nat) : Environment child where
  memory tick s := env.memory (offset + tick) s
  event tick s := env.event (offset + tick) s
  keeps tick s p h := env.keeps (offset + tick) s p (inside.1 p h)
  permitted tick s := by
    have rule := env.permitted (offset + tick) s
    exact ⟨fun p owned => rule.1 p (inside.2 p owned), fun p held => rule.2.1 p (inside.1 p held),
      fun p held => rule.2.2.1 p (inside.1 p held), fun p held => rule.2.2.2 p (inside.1 p held)⟩

theorem Contained.access {child parent : BorrowScope} (inside : Contained child parent)
    {e : AccessEvent} (owned : CallAccess child e) : CallAccess parent e :=
  ⟨fun p hit => inside.1 p (owned.1 p hit), fun p hit => inside.2 p (owned.2.1 p hit), owned.2.2⟩

inductive Decoded (profile : Expand.X86_64.LinkProfile) (base : Val) : Cpu → Instr → Prop where
  | caller {s i} : Crypto.X86_64.FieldReplay.fetch decode entryImage base s = some i → Decoded profile base s i
  | expand {s i} (r) : Expand.X86_64.fetch profile (expandBase base) r s = some i → Decoded profile base s i
  | multiply {s i} : PointMul.X86_64.NativeFetch (mulBase base) s i → Decoded profile base s i
  | encode {s i} : PointEncode.X86_64.NativeFetch (encodeBase base) s i → Decoded profile base s i

inductive ExecutableForm : Cpu → Instr → List Crypto.ARM64.Imported.DataAccess → Prop where
  | wrapperNop {s} : s.ms = none → ExecutableForm s nop []
  | expand {s i data} : Crypto.SHA512Block.X86_64.LinkedForm s i data → ExecutableForm s i data
  | multiply {s i data} : s.ms = none → PointMul.X86_64.NativeForm s i data → ExecutableForm s i data
  | encode {s i data} : s.ms = none → PointEncode.X86_64.NativeForm s i data → ExecutableForm s i data

theorem wrapperNop_step (s : Cpu) (live : s.ms = none) : step nop s = {s with rip := s.rip + 3#64} :=
  X86.step_nop _ live rfl

theorem ExecutableForm.memory {s i data} (form : ExecutableForm s i data) (m : Mem)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ q, effect.touches q → ObservedByte data true q) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | wrapperNop live =>
    refine ⟨.none, fun _ h => False.elim h, ?_, ?_⟩
    · rw [wrapperNop_step _ live]
      rfl
    · rw [wrapperNop_step {s with mem := m} live, wrapperNop_step s live]
      rfl
  | expand f => exact f.effects.2 m reads
  | multiply live f => exact f.memory m live reads
  | encode live f => exact f.memory m live reads

theorem ExecutableForm.overlay {s i data} (form : ExecutableForm s i data) (m : Mem) :
    ExecutableForm {s with mem := m} i data := by
  cases form with
  | wrapperNop live => exact .wrapperNop live
  | expand f => exact .expand (f.withMemory m)
  | multiply live f => exact .multiply live f.overlay
  | encode live f => exact .encode live f.overlay

theorem ExecutableForm.frame {s i data} (form : ExecutableForm s i data) (p : Val)
    (outside : ¬ObservedByte data true p) : (step i s).mem.read p = s.mem.read p := by
  obtain ⟨effect, touches, memory, _⟩ := form.memory s.mem (fun _ _ => rfl)
  rw [memory]
  exact effect.frame s.mem p (fun hit => outside (touches p hit))

inductive Scheduled (profile : Expand.X86_64.LinkProfile) (base : Val) (auth : Authority)
    {sc : BorrowScope} (env : Environment sc) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : Scheduled profile base auth env tick s [] s
  | step {tick s out i data events}
      (fetched : Decoded profile base {s with mem := env.memory tick s} i)
      (form : ExecutableForm {s with mem := env.memory tick s} i data)
      (allowed : PermittedAccesses auth s i data)
      (owned : CallAccess sc (ReportedAccess s.rip i data))
      (tail : Scheduled profile base auth env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events out) :
      Scheduled profile base auth env tick s ((s.rip, i, data) :: events) out

theorem Scheduled.append {profile base auth sc} {env : Environment sc} {tick s mid out front back}
    (first : Scheduled profile base auth env tick s front mid)
    (last : Scheduled profile base auth env (tick + front.length) mid back out) :
    Scheduled profile base auth env tick s (front ++ back) out := by
  induction first with
  | nil => exact last
  | step fetched form allowed owned tail ih =>
    exact .step fetched form allowed owned (ih (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm (List.length _) 1] using last))

theorem Scheduled.keepsCells {profile base auth sc} {env : Environment sc} {tick s out events}
    (run : Scheduled profile base auth env tick s events out) (p : Val) (held : sc.protected p)
    (outside : ∀ e ∈ events, ¬ObservedByte e.2.2 true p) : out.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | step fetched form allowed owned tail ih =>
    exact (ih (fun e found => outside e (List.mem_cons_of_mem _ found))).trans
      ((form.frame p (outside _ List.mem_cons_self)).trans (env.keeps _ _ p held))

theorem Scheduled.raceFree {profile base auth sc} {env : Environment sc} {tick s out events}
    (run : Scheduled profile base auth env tick s events out) :
    ∀ e ∈ events, ∀ n t, ¬DataRace (ReportedAccess e.1 e.2.1 e.2.2) (env.event n t) := by
  induction run with
  | nil => simp
  | step fetched form allowed owned tail ih =>
    intro e seen n t
    rcases List.mem_cons.mp seen with rfl | later
    · exact borrow_accesses_race_free _ _ _ owned (env.permitted n t)
    · exact ih e later n t


theorem Scheduled.ofExpand {profile base auth child parent}
    (inside : Contained child parent) (env : Environment parent) (offset : Nat) {tick s events out}
    (path : Expand.X86_64.Schedule profile (expandBase base) auth (inside.environment env offset) tick s events out)
    (owned : ∀ e ∈ events, CallAccess child (ReportedAccess e.1 e.2.1 e.2.2)) :
    Scheduled profile base auth env (offset + tick) s events out := by
  induction path with
  | nil => exact .nil _ _
  | step r fetched form allowed safe tail ih =>
    exact .step (.expand r fetched) (.expand form) allowed (inside.access (owned _ List.mem_cons_self))
      (by simpa only [Nat.add_assoc] using ih (fun e seen => owned e (List.mem_cons_of_mem _ seen)))

theorem Scheduled.ofMul {profile base auth child parent}
    (inside : Contained child parent) (env : Environment parent) (offset : Nat) {tick s events out}
    (path : PointMul.X86_64.ScheduledPath (mulBase base) auth (inside.environment env offset) tick s events out)
    (owned : ∀ e ∈ events, CallAccess child (ReportedAccess e.1 e.2.1 e.2.2)) :
    Scheduled profile base auth env (offset + tick) s events out := by
  induction path with
  | nil => exact .nil _ _
  | step live fetched form allowed tail ih =>
    exact .step (.multiply fetched) (.multiply live form.overlay) allowed (inside.access (owned _ List.mem_cons_self))
      (by simpa only [Nat.add_assoc] using ih (fun e seen => owned e (List.mem_cons_of_mem _ seen)))

theorem Scheduled.ofEncode {profile base auth child parent}
    (inside : Contained child parent) (env : Environment parent) (offset : Nat) {tick s events out}
    (path : PointEncode.X86_64.ScheduledPath (encodeBase base) auth (inside.environment env offset) tick s events out)
    (owned : ∀ e ∈ events, CallAccess child (ReportedAccess e.1 e.2.1 e.2.2)) :
    Scheduled profile base auth env (offset + tick) s events out := by
  induction path with
  | nil => exact .nil _ _
  | step live fetched form allowed tail ih =>
    exact .step (.encode fetched) (.encode live form.overlay) allowed (inside.access (owned _ List.mem_cons_self))
      (by simpa only [Nat.add_assoc] using ih (fun e seen => owned e (List.mem_cons_of_mem _ seen)))

end Crypto.Ed25519.PublicKey.X86_64.Qualified

