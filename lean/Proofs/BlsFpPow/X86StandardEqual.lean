import Proofs.BlsFpPow.X86StandardScheduled
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.X86_64 (Event Environment ReportedAccess)

def instructionBound : Nat := 500000

set_option maxRecDepth 16000 in
private theorem total_fits :
    14 * (Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + 8) + 1021 + roundsBudget + 35 ≤ instructionBound := by
  decide +kernel

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem paired {base : Val} {a b : Invocation false base} (same : SamePublic a b) :
    ∃ outS outT events, events.length ≤ instructionBound ∧
      Native false base a.authority a.cpu events outS ∧ Native false base b.authority b.cpu events outT ∧
      Result a outS ∧ Result b outT := by
  obtain ⟨s, t, beforeEvents, frontSize, frontS, frontT, scanS, scanT, tableS, tableT⟩ := table_and_scan_public same
  obtain ⟨evalS, evalT, powerEvents, roundSize, powerS, powerT, resS, resT⟩ :=
    scanned_public same scanS scanT (frontS.keeps_code a.wrapperRights a.image) (frontT.keeps_code b.wrapperRights b.image)
      (frontS.keeps_code a.productRights a.multiply) (frontT.keeps_code b.productRights b.multiply) tableS tableT
  obtain ⟨events, size, runS, runT, resultS, resultT⟩ := finish_paired same (frontS.append powerS) (frontT.append powerT) resS.frame resT.frame resS.value resT.value resS.pc resT.pc
  refine ⟨_, _, events, ?_, runS, runT, resultS, resultT⟩
  rw [size, List.length_append]
  exact (Nat.add_le_add_right (Nat.add_le_add frontSize roundSize) 35).trans total_fits

private theorem same_self {base : Val} (c : Invocation false base) : SamePublic c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation false
  Environment := fun {base} c => Environment (scope false base c.cpu)
  Profile := fun _ => Unit
  scope := fun {base} c => scope false base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule false base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule false base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := SamePublic

namespace bls_fp_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, count, path, _, result, _⟩ := paired (same_self c)
    obtain ⟨out, run, value, grant⟩ := scheduled_value c env path result
    exact ⟨out, events, run, count, value, fun e he p hp => (List.mem_singleton.mp hp).symm ▸ grant e he⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, _, pathA, pathB, valueA, valueB⟩ := paired same
    obtain ⟨outA, nativeA, _, _⟩ := scheduled_value a envA pathA valueA
    obtain ⟨outB, nativeB, _, _⟩ := scheduled_value b envB pathB valueB
    exact ⟨outA, outB, events, events.length, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp_pow
end Crypto.BlsFpPow.X86_64.Standard.StandardCall
