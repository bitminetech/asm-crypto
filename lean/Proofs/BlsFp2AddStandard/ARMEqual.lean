import Proofs.BlsFp2AddStandard.ARMFPCR
import Proofs.BlsFp2AddStandard.ARMTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2AddStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256 (BorrowedNative)

def stepCount : Nat := enter.length + 1 + Crypto.BlsFpAdd.ARM64.Standard.fullCode.length +
  upperArgs.length + 1 + Crypto.BlsFpAdd.ARM64.Standard.fullCode.length + leave.length

structure VerifiedResult {base : Word} (c : Call base) (out : Arm64.State) : Prop where
  native : Result c out
  unchanged : ∀ p, (scope base c.cpu).protected p → ¬ (scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := VerifiedResult
  stepBound := fun _ => stepCount
  scheduled := fun {base} c env events out =>
    LinkedSchedule (program base) env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule (program base) env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := PublicRegisters publicEntry a.cpu b.cpu

namespace bls_fp2_add

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun outcome => outcome.1)
  · intro base call env
    obtain ⟨r, _, out, _, schedule, result, _, preserved, access⟩ := ambient_result call env
    exact ⟨out, r.observations, schedule, Nat.le_of_eq r.count, ⟨result, preserved⟩,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same profile
    obtain ⟨rA, _, outA, _, scheduleA, _, _, _, _⟩ := ambient_result a envA
    obtain ⟨rB, _, outB, _, scheduleB, _, _, _, _⟩ := ambient_result b envB
    have viewSame : PublicRegisters publicEntry (clipped a).cpu (clipped b).cpu :=
      ⟨same.pc, same.stack, same.values⟩
    rw [← paired_trace rA rB viewSame] at scheduleB
    exact ⟨outA, outB, rA.observations, _, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

#print axioms equal

end bls_fp2_add
end Crypto.BlsFp2AddStandard.ARM64
