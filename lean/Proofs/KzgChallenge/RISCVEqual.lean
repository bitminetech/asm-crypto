import Proofs.KzgChallenge.RISCVShortSchedule

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)
open EthLib.Base.ByteOrder (toLE)

structure Call (base : Addr) where
  image : Image
  input : FullInvocation image base ⊕ Short image base

variable {base : Addr}

def Call.cpu : Call base → CPU
  | ⟨_, .inl a⟩ => a.cpu
  | ⟨_, .inr b⟩ => b.cpu

def Call.held : Call base → BorrowScope
  | ⟨i, .inl a⟩ => scope i base a.cpu
  | ⟨i, .inr b⟩ => shortScope i base b.cpu

def Call.Environment : Call base → Type
  | ⟨_, .inl a⟩ => a.Environment
  | ⟨_, .inr b⟩ => b.Environment

def Call.event : (c : Call base) → c.Environment → Nat → CPU → AccessEvent
  | ⟨_, .inl _⟩, env => env.event
  | ⟨_, .inr _⟩, env => env.event

theorem Call.permitted (c : Call base) (env : c.Environment) (tick : Nat) (s : CPU) :
    EnvironmentAccess c.held (c.event env tick s) := by
  obtain ⟨_, a | b⟩ := c
  · exact FullInvocation.Environment.permitted (c := a) env tick s
  · exact Short.Environment.permitted (c := b) env tick s

def Call.Result (c : Call base) (out : CPU × Machine) : Prop :=
  match c.input with
  | .inl a =>
    RISCV64.Result a out.1 ∧
    encode (readLimbs out.1.mem (resultRegion a.cpu).base) =
      toLE 32 ((EthLib.Cryptography.Kzg.computeChallenge a.blob ⟨a.commitment⟩).val *
        2 ^ 256 % Crypto.Kzg.FrSub.modulus)
  | .inr b => Short.Result b out.1

def Call.Run : (c : Call base) → c.Environment → List (List Access) → CPU × Machine → Prop
  | ⟨_, .inl a⟩, env => Execution (c := a) env
  | ⟨_, .inr b⟩, env => b.Execution env

structure Public (a b : Call base) : Prop where
  image : a.image = b.image
  registers : SameRegisters a.cpu b.cpu
  size : (allocation a.cpu).bytes = (allocation b.cpu).bytes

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
  stepBound := fun _ => stepBound
  scheduled := Call.Run
  costed := fun c env profile events out cost => c.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Public

private theorem complete : specification.Complete := by
  intro base c env
  obtain ⟨i, a | b⟩ := c
  · obtain ⟨out, events, _, ran, bound, result, allowed⟩ := run_call a env
    refine ⟨out, events, ran, bound, ⟨result, result.value.trans (referenceBytes_eq_computeChallenge _ _)⟩, ?_⟩
    intro e hit access member
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    exact allowed _ hit _ hx
  · obtain ⟨out, ran, count, result, allowed⟩ := b.run env
    have bound : b.events.length ≤ stepBound := by rw [count]; unfold stepBound; omega
    refine ⟨out, b.events, ran, bound, result, ?_⟩
    intro e hit access member
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    exact allowed _ hit _ hx

private theorem timing : specification.Timing := by
  intro base c d envC envD same profile
  obtain ⟨i, a⟩ := c
  obtain ⟨j, b⟩ := d
  obtain ⟨image, regs, size⟩ := same
  change i = j at image
  subst j
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      obtain ⟨s, events, left, runA, _⟩ := run_call a envC
      obtain ⟨t, other, right, runB, _⟩ := run_call b envD
      have eq := trace_public regs left right
      subst other
      exact ⟨s, t, events, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
    | inr b =>
      change (allocation a.cpu).bytes = (allocation b.cpu).bytes at size
      exact False.elim ((Nat.not_lt.mpr a.enough) (show (allocation a.cpu).bytes < 131240 by rw [size]; exact b.short))
  | inr a =>
    cases b with
    | inl b =>
      change (allocation a.cpu).bytes = (allocation b.cpu).bytes at size
      exact False.elim ((Nat.not_lt.mpr b.enough) (show (allocation b.cpu).bytes < 131240 by rw [← size]; exact a.short))
    | inr b =>
      obtain ⟨s, runA, _⟩ := a.run envC
      obtain ⟨t, runB, _⟩ := b.run envD
      have eq : a.events = b.events := Short.public_events regs
      rw [← eq] at runB
      exact ⟨s, t, a.events, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace kzg_challenge

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ _ => 1) (fun run => run.1)

#print axioms equal

end kzg_challenge
end Crypto.Kzg.Challenge.RISCV64
