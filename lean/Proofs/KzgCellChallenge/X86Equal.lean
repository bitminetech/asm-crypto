import Proofs.KzgCellChallenge.X86Complete

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

namespace Crypto.Kzg.CellChallenge.X86_64.Guard

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Val) where
  image : Image
  input : Enough image base ⊕ Short base

variable {base : Val}

def Call.entry : Call base → Entry base
  | ⟨_, .inl a⟩ => a.toEntry
  | ⟨_, .inr b⟩ => b.toEntry

def Call.held : Call base → BorrowScope
  | ⟨i, .inl a⟩ => a.scope
  | ⟨i, .inr b⟩ => shortScope b.toEntry

def Call.Environment : Call base → Type
  | ⟨_, .inl a⟩ => a.Environment
  | ⟨_, .inr b⟩ => b.Environment

def Call.event : (c : Call base) → c.Environment → Nat → Cpu → AccessEvent
  | ⟨_, .inl _⟩, env => env.event
  | ⟨_, .inr _⟩, env => env.event

theorem Call.permitted (c : Call base) (env : c.Environment) (tick : Nat) (s : Cpu) :
    EnvironmentAccess c.held (c.event env tick s) := by
  obtain ⟨_, a | b⟩ := c
  · exact env.permitted tick s
  · exact env.permitted tick s


def Call.Result : Call base → Cpu → Prop
  | ⟨_, .inl a⟩, out => a.Result out
  | ⟨_, .inr b⟩, out => b.Result out

def Call.Run : (c : Call base) → c.Environment → List Event → Cpu → Prop
  | ⟨_, .inl a⟩, env => a.Execution env
  | ⟨_, .inr b⟩, env => b.Execution env

def Call.bound : Call base → Nat
  | ⟨i, .inl a⟩ => 13 + stepBound i a.args
  | ⟨_, .inr _⟩ => 15

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := Call.held
  accesses e := [eventAccess e]
  environmentAccess := fun {_ c} env tick state => c.event env tick state
  permittedEnvironment := fun {_ c} env tick state => c.permitted env tick state
  result := Call.Result
  stepBound := Call.bound
  scheduled := Call.Run
  costed := fun c env profile events out cost => c.Run env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => a.image = b.image ∧ Public a.entry b.entry

private theorem complete : specification.Complete := by
  intro base c env
  obtain ⟨i, a | b⟩ := c
  · obtain ⟨out, events, _, ran, bound, result, allowed⟩ := a.run env
    refine ⟨out, a.head ++ events, ran, bound, result, ?_⟩
    intro e hit access member
    obtain rfl := List.mem_singleton.mp member
    exact allowed _ hit
  · obtain ⟨out, ran, count, result, allowed⟩ := b.run env
    refine ⟨out, b.events, ran, Nat.le_of_eq count, result, ?_⟩
    intro e hit access member
    obtain rfl := List.mem_singleton.mp member
    exact allowed _ hit

private theorem timing : specification.Timing := by
  intro base c d envC envD same profile
  obtain ⟨i, a⟩ := c
  obtain ⟨j, b⟩ := d
  obtain ⟨image, h⟩ := same
  change i = j at image
  subst j
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change Public a.toEntry b.toEntry at h
      obtain ⟨s, events, left, runA, _⟩ := a.run envC
      obtain ⟨t, other, right, runB, _⟩ := b.run envD
      have eq := trace_public (Public.enough h) left right
      rw [← eq, ← h.head] at runB
      exact ⟨s, t, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
    | inr b =>
      change Public a.toEntry b.toEntry at h
      have le := a.sufficient
      rw [h.bound, h.extent] at le
      exact False.elim (Nat.not_lt.mpr le b.small)
  | inr a =>
    cases b with
    | inl b =>
      change Public a.toEntry b.toEntry at h
      have lt := a.small
      rw [h.bound, h.extent] at lt
      exact False.elim (Nat.not_lt.mpr b.sufficient lt)
    | inr b =>
      change Public a.toEntry b.toEntry at h
      obtain ⟨s, runA, _⟩ := a.run envC
      obtain ⟨t, runB, _⟩ := b.run envD
      rw [← Public.short h] at runB
      exact ⟨s, t, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

end Crypto.Kzg.CellChallenge.X86_64.Guard

namespace Crypto.Kzg.CellChallenge.X86_64.kzg_cell_challenge

open Crypto.Baseline

def requirements : Stateless.Requirements := Guard.specification.requirements

theorem equal : Stateless.Equal requirements := by
  exact Guard.specification.equal Guard.complete Guard.timing (fun _ _ => 1) (fun run => run.1)

#print axioms equal
end Crypto.Kzg.CellChallenge.X86_64.kzg_cell_challenge
