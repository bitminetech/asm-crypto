import Proofs.KzgChallenge.X86ShortSchedule

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

structure Call (base : Val) where
  image : Image
  input : FullInvocation image base ⊕ Short image base

variable {base : Val}

def Call.cpu : Call base → Cpu
  | ⟨_, .inl a⟩ => a.cpu
  | ⟨_, .inr b⟩ => b.cpu

def Call.held : Call base → BorrowScope
  | ⟨i, .inl a⟩ => scope i base a.cpu
  | ⟨i, .inr b⟩ => shortScope i base b.cpu

abbrev Call.Environment (c : Call base) := Crypto.X86_64.Environment c.held

def Call.Result (c : Call base) (out : Cpu) : Prop :=
  match c.input with
  | .inl a =>
    X86_64.Result a out ∧
    toLE 32 (readLimbs out.mem (resultRegion a.cpu).base).value =
      toLE 32 ((EthLib.Cryptography.Kzg.computeChallenge a.blob ⟨a.commitment⟩).val *
        2 ^ 256 % Crypto.Kzg.FrSub.modulus)
  | .inr b => Short.Result b out

def Call.Run : (c : Call base) → c.Environment → List Event → Cpu → Prop
  | ⟨_, .inl a⟩, env => Execution (c := a) env
  | ⟨_, .inr b⟩, env => b.Execution env

structure Public (a b : Call base) : Prop where
  image : a.image = b.image
  result : a.cpu.regs.get .rcx = b.cpu.regs.get .rcx
  blob : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  commitment : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  work : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
  size : (allocation a.cpu).bytes = (allocation b.cpu).bytes

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := Call.held
  accesses e := [eventAccess e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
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
    exact (List.mem_singleton.mp member).symm ▸ allowed e hit
  · obtain ⟨out, ran, count, result, allowed⟩ := b.run env
    have bound : b.events.length ≤ stepBound := by rw [count]; unfold stepBound; omega
    refine ⟨out, b.events, ran, bound, result, ?_⟩
    intro e hit access member
    exact (List.mem_singleton.mp member).symm ▸ allowed e hit

private theorem timing : specification.Timing := by
  intro base c d envC envD same profile
  obtain ⟨i, a⟩ := c
  obtain ⟨j, b⟩ := d
  obtain ⟨image, result, blob, commitment, work, stack, link, size⟩ := same
  change i = j at image
  subst j
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      obtain ⟨s, events, left, runA, _⟩ := run_call a envC
      obtain ⟨t, other, right, runB, _⟩ := run_call b envD
      have agreed : SamePublic a b := ⟨result, blob, commitment, work, stack, link⟩
      have eq := trace_public agreed left right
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
      have eq : a.events = b.events := Short.public_events stack work
      rw [← eq] at runB
      exact ⟨s, t, a.events, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace kzg_challenge

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ _ => 1) (fun run => run.1)

#print axioms equal

end kzg_challenge
end Crypto.Kzg.Challenge.X86_64
