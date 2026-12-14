import Proofs.KzgCellChallenge.ARMFull
import Proofs.KzgCellChallenge.ARMShort

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.CellChallenge.ARM64.Qualified

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

structure Call (base : Word) where
  image : Image
  fpcr : BitVec 32
  input : Enough image base ⊕ Short image base

variable {base : Word}

def Call.entry : Call base → Entry base
  | ⟨_, _, .inl a⟩ => a.toEntry
  | ⟨_, _, .inr b⟩ => b.toEntry

noncomputable def Call.held : Call base → BorrowScope
  | ⟨_, _, .inl a⟩ => a.body.scope
  | ⟨_, _, .inr b⟩ => shortScope b.toEntry

def Call.Environment (c : Call base) := BorrowEnvironment c.held (fun _ => True)

def Call.Result (c : Call base) (out : State) : Prop :=
  out.fpcr = c.fpcr ∧
  match c.input with
  | .inl a => a.Result out.cpu
  | .inr b => b.Result out.cpu

def Call.Run : (c : Call base) → c.Environment → List InstructionObservation → State → Prop
  | ⟨_, fpcr, .inl a⟩, env => a.Execution env fpcr
  | ⟨i, fpcr, .inr b⟩, env => FramedSchedule (programs i base) env modelStep
      (modelEnvironment env) 0 ⟨b.cpu, fpcr⟩

noncomputable def Call.bound : Call base → Nat
  | ⟨_, _, .inl a⟩ => a.bound
  | ⟨_, _, .inr _⟩ => 30

noncomputable def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := Call.held
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result := Call.Result
  stepBound := Call.bound
  scheduled := Call.Run
  costed := fun c env profile events out cost => c.Run env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => a.image = b.image ∧ Public a.entry b.entry

private theorem complete : specification.Complete := by
  intro base c env
  obtain ⟨i, fpcr, a | b⟩ := c
  · obtain ⟨out, events, _, ran, bound, result, allowed⟩ := a.execute env fpcr
    refine ⟨⟨out, fpcr⟩, a.head ++ events, ran, bound, ⟨rfl, result⟩, ?_⟩
    intro e hit access member
    obtain rfl := List.mem_singleton.mp member
    exact allowed _ hit
  · obtain ⟨out, ran, result, allowed⟩ := b.execute env
    refine ⟨⟨out, fpcr⟩, b.events, lift_schedule ran fpcr, Nat.le_of_eq b.count, ⟨rfl, result⟩, ?_⟩
    intro e hit access member
    obtain rfl := List.mem_singleton.mp member
    exact allowed _ hit

private theorem timing : specification.Timing := by
  intro base c d envC envD same profile
  obtain ⟨i, fp, a⟩ := c
  obtain ⟨j, fq, b⟩ := d
  obtain ⟨image, h⟩ := same
  change i = j at image
  subst j
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change Public a.toEntry b.toEntry at h
      obtain ⟨s, events, left, runA, _⟩ := a.execute envC fp
      obtain ⟨t, other, right, runB, _⟩ := b.execute envD fq
      have eq := trace_public (Public.enough h) left right
      have hd : a.head = b.head := h.initial a.front b.front
      rw [← eq, ← hd] at runB
      exact ⟨⟨s, fp⟩, ⟨t, fq⟩, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
    | inr b =>
      change Public a.toEntry b.toEntry at h
      have le := a.sufficient
      rw [h.bound, h.extent] at le
      exact False.elim (Nat.not_lt.mpr le b.insufficient)
  | inr a =>
    cases b with
    | inl b =>
      change Public a.toEntry b.toEntry at h
      have lt := a.insufficient
      rw [h.bound, h.extent] at lt
      exact False.elim (Nat.not_lt.mpr b.sufficient lt)
    | inr b =>
      change Public a.toEntry b.toEntry at h
      obtain ⟨s, runA, _⟩ := a.execute envC
      obtain ⟨t, runB, _⟩ := b.execute envD
      have eq : a.events = b.events := by
        unfold Short.events
        rw [h.initial a.front b.front, h.stack, h.link]
      rw [← eq] at runB
      exact ⟨⟨s, fp⟩, ⟨t, fq⟩, _, _, ⟨lift_schedule runA fp, rfl⟩, ⟨lift_schedule runB fq, rfl⟩⟩

end Crypto.Kzg.CellChallenge.ARM64.Qualified

namespace Crypto.Kzg.CellChallenge.ARM64.kzg_cell_challenge
open Crypto.Baseline

noncomputable def requirements : Stateless.Requirements := Qualified.specification.requirements

theorem equal : Stateless.Equal requirements :=
  Qualified.specification.equal Qualified.complete Qualified.timing (fun _ _ => 1) (fun run => run.1)

#print axioms equal
end Crypto.Kzg.CellChallenge.ARM64.kzg_cell_challenge
