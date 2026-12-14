import Proofs.KzgCellChallenge.RISCVComplete

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

namespace Crypto.Kzg.CellChallenge.RISCV64.Qualified

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)
open EthLib.Base.ByteOrder (toLE)

structure Call (base : Addr) where
  image : Image
  input : Enough image base ⊕ Short base

variable {base : Addr}

def Call.entry : Call base → Entry base
  | ⟨_, .inl a⟩ => a.toEntry
  | ⟨_, .inr b⟩ => b.toEntry

def Call.held : Call base → BorrowScope
  | ⟨i, .inl a⟩ => a.scope
  | ⟨i, .inr b⟩ => shortScope b.toEntry

def Call.Environment : Call base → Type
  | ⟨_, .inl a⟩ => a.Environment
  | ⟨_, .inr b⟩ => b.toEntry.Environment (shortScope b.toEntry)

def Call.event : (c : Call base) → c.Environment → Nat → CPU → AccessEvent
  | ⟨_, .inl _⟩, env => env.event
  | ⟨_, .inr _⟩, env => env.event

theorem Call.permitted (c : Call base) (env : c.Environment) (tick : Nat) (s : CPU) :
    EnvironmentAccess c.held (c.event env tick s) := by
  obtain ⟨_, a | b⟩ := c
  · exact env.toEnvironment.permitted tick s
  · exact env.permitted tick s


def Call.Result : Call base → CPU × Machine → Prop
  | ⟨_, .inl a⟩, out => a.Result out.1
  | ⟨_, .inr b⟩, out => b.Result out.1

def Call.schedule : (c : Call base) → c.Environment → Crypto.RISCV64.MemorySchedule c.held.protected
  | ⟨_, .inl _⟩, env => env.schedule
  | ⟨_, .inr _⟩, env => env.schedule

def Call.machine : (c : Call base) → c.Environment → Machine
  | ⟨_, .inl _⟩, env => env.machine
  | ⟨_, .inr _⟩, env => env.machine

open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)

def Call.Rest : (c : Call base) → c.Environment → Machine → CPU →
    List (List Access) → List (List Access) → CPU × Machine → Prop
  | ⟨_, .inl a⟩, env, m, s, head, events, out =>
    head = a.head ∧ ∃ (sys : SystemRegistersAgree env.machine m)
      (state : StateAgrees m s) (eq : Crypto.RISCV64.BorrowAgreement a.scope.protected a.body.cpu s)
      (tail : List (List Access)),
      RISCV64.Execution (Enough.tailEnv (c := a) env m s sys state eq) tail out ∧ events = head ++ tail
  | ⟨_, .inr _⟩, env, m, s, head, events, out =>
    events = head ∧ out = (s, m) ∧ StateAgrees m s ∧ SystemRegistersAgree env.machine m

def Call.Run (c : Call base) (env : c.Environment) (events : List (List Access)) (out : CPU × Machine) : Prop :=
  ∃ head m s, ScalarRun (c.schedule env) 0 (c.machine env) c.entry.cpu head m s ∧
    c.Rest env m s head events out

private theorem full_run {i : Image} {c : Enough i base} {env : c.Environment} {events out}
    (run : c.Execution env events out) : (Call.mk i (.inl c)).Run env events out := by
  obtain ⟨m, s, sys, state, eq, tail, steps, rest, joined⟩ := run
  exact ⟨c.head, m, s, steps, rfl, sys, state, eq, tail, rest, joined⟩

private theorem short_run {i : Image} {c : Short base} {env : c.toEntry.Environment (shortScope c.toEntry)}
    {events out} (run : c.Execution env events out) : (Call.mk i (.inr c)).Run env events out :=
  ⟨events, out.2, out.1, run.1, rfl, rfl, run.2⟩

def Call.bound : Call base → Nat
  | ⟨_, .inl a⟩ => 15 + instructionBound a.args
  | ⟨_, .inr _⟩ => 17

def specification : BorrowedNative where
  State := CPU × Machine
  Event := List Access
  Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := Call.held
  accesses e := e.map memoryEvent
  environmentAccess := fun {_ c} env tick state => c.event env tick state.1
  permittedEnvironment := fun {_ c} env tick state => c.permitted env tick state.1
  result := Call.Result
  stepBound := Call.bound
  scheduled := Call.Run
  costed := fun c env profile events out cost => c.Run env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => a.image = b.image ∧ Public a.entry b.entry

private theorem complete : specification.Complete := by
  intro base c env
  obtain ⟨i, a | b⟩ := c
  · obtain ⟨out, events, _, ran, bound, result, allowed⟩ := a.run env
    refine ⟨out, a.head ++ events, full_run ran, bound, result, ?_⟩
    intro e hit access member
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    exact allowed _ hit _ hx
  · obtain ⟨out, ran, count, result, allowed⟩ := b.run env
    refine ⟨out, b.events, short_run (i := i) ran, Nat.le_of_eq count, result, ?_⟩
    intro e hit access member
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    exact allowed _ hit _ hx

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
      exact ⟨s, t, _, _, ⟨full_run (c := a) runA, rfl⟩, ⟨full_run (c := b) runB, rfl⟩⟩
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
      exact ⟨s, t, _, _, ⟨short_run (i := i) (c := a) runA, rfl⟩, ⟨short_run (i := i) (c := b) runB, rfl⟩⟩

end Crypto.Kzg.CellChallenge.RISCV64.Qualified

namespace Crypto.Kzg.CellChallenge.RISCV64.kzg_cell_challenge

open Crypto.Baseline

def requirements : Stateless.Requirements := Qualified.specification.requirements

theorem equal : Stateless.Equal requirements := by
  exact Qualified.specification.equal Qualified.complete Qualified.timing (fun _ _ => 1) (fun run => run.1)

#print axioms equal
end Crypto.Kzg.CellChallenge.RISCV64.kzg_cell_challenge
