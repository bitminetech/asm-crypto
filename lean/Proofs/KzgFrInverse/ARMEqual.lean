import Proofs.KzgFrInverse.ARMPublicInverse

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE_toLE toLE)

def inputBytes {base : Word} (c : Invocation base) : ScalarBytes :=
  toLE 32 (readLimbs c.cpu.mem (c.cpu.readReg64 .x1)).value

def resultBytes {base : Word} (c : Invocation base) (s : State) : ScalarBytes :=
  toLE 32 (readLimbs s.mem (c.cpu.readReg64 .x0)).value

theorem ScheduleResult.reference {base : Word} {c : Invocation base} {s : State} (result : ScheduleResult c s) :
    resultBytes c s = referenceBytes (inputBytes c) := by
  have decodeInput : decode (inputBytes c) = decodeValue (readLimbs c.cpu.mem (c.cpu.readReg64 .x1)).value := by
    rw [decode, inputBytes, ofLE_toLE]
    have fits : (readLimbs c.cpu.mem (c.cpu.readReg64 .x1)).value < 256 ^ 32 :=
      (readLimbs c.cpu.mem (c.cpu.readReg64 .x1)).value_lt
    rw [Nat.mod_eq_of_lt fits]
  rw [resultBytes, result.value, referenceBytes, decodeInput]
  rfl

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} call => scope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun call out => ScheduleResult call out ∧ resultBytes call out = referenceBytes (inputBytes call)
  stepBound _ := 114814
  scheduled := fun {base} call env events out => LinkedSchedule (imageAt base) env 0 call.cpu events out
  costed := fun {base} call env profile events out cost =>
    LinkedSchedule (imageAt base) env 0 call.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := PublicCall a b

attribute [local irreducible] serial

namespace kzg_fr_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base call env
    obtain ⟨trace, bound, path, _⟩ := inverse_paired (a := call) (b := call) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, run, each, effect⟩ := scheduled_with_trace call (serial_result call) path env 0
    exact ⟨out, trace, run, bound, ⟨effect, effect.reference⟩, fun e used a member => (List.mem_singleton.mp member).symm ▸ each e used⟩
  · intro base a b envA envB same profile
    obtain ⟨trace, outA, outB, left, right⟩ := scheduled_public same envA envB 0
    exact ⟨outA, outB, trace, (trace.map profile).sum, ⟨left, rfl⟩, ⟨right, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

end kzg_fr_inverse
end Crypto.Kzg.FrInverse.ARM64

#print axioms Crypto.Kzg.FrInverse.ARM64.kzg_fr_inverse.equal
