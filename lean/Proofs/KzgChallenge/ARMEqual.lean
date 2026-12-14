import Proofs.KzgChallenge.ARMFull
import Proofs.KzgChallenge.ARMShort
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.Challenge.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

structure Call (base : Word) where
  image : Image
  fpcr : BitVec 32
  input : Full image base ⊕ Short image base

variable {base : Word}

def Call.cpu (c : Call base) : Arm64.State :=
  match c.input with
  | .inl a => a.cpu
  | .inr b => b.cpu

def Call.held (c : Call base) : BorrowScope :=
  match c.input with
  | .inl a => scope c.image base a.cpu
  | .inr b => shortScope base b.cpu

def Call.Environment (c : Call base) := BorrowEnvironment c.held (fun _ => True)

def Call.Result (c : Call base) (out : State) : Prop :=
  out.fpcr = c.fpcr ∧
  match c.input with
  | .inl a =>
    Full.Result a out.cpu ∧
    encode (readLimbs out.cpu.mem (resultRegion a.cpu).base) =
      toLE 32 ((EthLib.Cryptography.Kzg.computeChallenge a.blob ⟨a.commitment⟩).val *
        2 ^ 256 % Crypto.Kzg.FrSub.modulus)
  | .inr b => Short.Result b out.cpu

def Call.Run (c : Call base) (env : c.Environment) (events : List InstructionObservation) (out : State) :=
  match c.input with
  | .inl _ => FullSchedule c.image base env c.fpcr c.cpu events out
  | .inr _ => FramedSchedule (text c.image base) env modelStep (modelEnvironment env) 0 ⟨c.cpu, c.fpcr⟩ events out

structure Public (c d : Call base) : Prop where
  image : c.image = d.image
  stack : c.cpu.sp = d.cpu.sp
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr
  output : c.cpu.readReg64 .x3 = d.cpu.readReg64 .x3
  blob : c.cpu.readReg64 .x0 = d.cpu.readReg64 .x0
  commitment : c.cpu.readReg64 .x1 = d.cpu.readReg64 .x1
  scratch : c.cpu.readReg64 .x2 = d.cpu.readReg64 .x2
  size : (allocation c.cpu).bytes = (allocation d.cpu).bytes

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
  stepBound := fun {base} c => fullBound c.image base c.cpu
  scheduled := Call.Run
  costed := fun c env profile events out cost => c.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Public

private theorem complete : specification.Complete := by
  intro base c env
  obtain ⟨image, fpcr, a | b⟩ := c
  · obtain ⟨out, events, _, run, bound, result, owned⟩ := a.execute env fpcr
    refine ⟨⟨out, fpcr⟩, events, run, bound,
      ⟨rfl, result, result.value.trans (referenceBytes_eq_computeChallenge _ _)⟩, ?_⟩
    intro e hit access member
    exact (List.mem_singleton.mp member).symm ▸ owned e hit
  · obtain ⟨out, run, bound, result, owned⟩ := b.execute env
    refine ⟨⟨out, fpcr⟩, b.events, lift_schedule run fpcr, Nat.le_trans bound (Nat.le_add_right _ _), ⟨rfl, result⟩, ?_⟩
    intro e hit access member
    exact (List.mem_singleton.mp member).symm ▸ owned e hit

private theorem timing : specification.Timing := by
  intro base c d envC envD same profile
  obtain ⟨i, x, a⟩ := c
  obtain ⟨j, y, b⟩ := d
  obtain ⟨image, stack, link, output, blob, commitment, scratch, size⟩ := same
  change i = j at image
  subst j
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      obtain ⟨s, events, left, runA, _⟩ := a.execute envC x
      obtain ⟨t, other, right, runB, _⟩ := b.execute envD y
      have agreed : SamePublic a.project b.project := ⟨stack, link, output, blob, commitment, scratch⟩
      have eq := trace_public agreed left right
      subst other
      exact ⟨⟨s, x⟩, ⟨t, y⟩, events, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
    | inr b =>
      change (allocation a.cpu).bytes = (allocation b.cpu).bytes at size
      exact False.elim ((Nat.not_lt.mpr a.enough) (show (allocation a.cpu).bytes < 131240 by rw [size]; exact b.short))
  | inr a =>
    cases b with
    | inl b =>
      change (allocation a.cpu).bytes = (allocation b.cpu).bytes at size
      exact False.elim ((Nat.not_lt.mpr b.enough) (show (allocation b.cpu).bytes < 131240 by rw [← size]; exact a.short))
    | inr b =>
      obtain ⟨s, runA, _⟩ := a.execute envC
      obtain ⟨t, runB, _⟩ := b.execute envD
      have eq : a.events = b.events := by
        change a.cpu.sp = b.cpu.sp at stack
        change a.cpu.readReg64 .lr = b.cpu.readReg64 .lr at link
        change a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2 at scratch
        unfold Short.events
        rw [stack, scratch, link]
      rw [← eq] at runB
      exact ⟨⟨s, x⟩, ⟨t, y⟩, a.events, _, ⟨lift_schedule runA x, rfl⟩, ⟨lift_schedule runB y, rfl⟩⟩

namespace kzg_challenge

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ _ => 1) (fun run => run.1)

#print axioms equal

end kzg_challenge
end Crypto.Kzg.Challenge.ARM64
