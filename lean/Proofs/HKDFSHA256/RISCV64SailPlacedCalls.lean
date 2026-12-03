import Proofs.HKDFSHA256.RISCV64ExtractSymbolicEqual
import Proofs.HKDFSHA256.RISCV64ExpandSymbolicEqual
import Proofs.HMACSHA256.RISCV64SailPlacedCalls

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline
open Crypto.HMACSHA256.RISCV64
  (NativeEnvironment SailCallPlacement PlacedSailTransfer LinkedDecodeCoverage OwnedTiming
    CostedScheduledExecution instructionUnits)

set_option maxRecDepth 16384

abbrev ExtractPlacedSailEnvironment {base : Addr} (call : ExtractInvocation base) :=
  Σ env : NativeEnvironment call.scope call.state,
    SailCallPlacement base call.scope call.state env.schedule

abbrev ExpandPlacedSailEnvironment {base : Addr} (call : ExpandInvocation base) :=
  Σ env : NativeEnvironment call.scope call.state,
    SailCallPlacement base call.scope call.state env.schedule

def extractPlacedSailTransfer (decoders : LinkedDecodeCoverage) : PlacedSailTransfer extractSpecification where
  Environment := ExtractPlacedSailEnvironment
  lower env := env.1
  execution env := env.2.observedExec
  realize := fun {_base} {_call} env {_events} {_out} run owned =>
    env.2.realize_linked decoders run owned

def expandPlacedSailTransfer (decoders : LinkedDecodeCoverage) : PlacedSailTransfer expandSpecification where
  Environment := ExpandPlacedSailEnvironment
  lower env := env.1
  execution env := env.2.observedExec
  realize := fun {_base} {_call} env {_events} {_out} run owned =>
    env.2.realize_linked decoders run owned

private theorem map_owned {scope : BorrowScope} {events : List (List Access)}
    (owned : ∀ event ∈ events, ∀ access ∈ event, CallAccess scope (memoryEvent access)) :
    ∀ event ∈ events, ∀ access ∈ event.map memoryEvent, CallAccess scope access := by
  intro event shown access member
  obtain ⟨operand, seen, rfl⟩ := List.mem_map.mp member
  exact owned event shown operand seen

private theorem extractOwnedTiming : OwnedTiming extractSpecification := by
  intro base l r envL envR same profile
  obtain ⟨u, v, events, cost, ranL, ranR, ownedL, ownedR⟩ :=
    extract_timing_owned l r envL envR same profile
  exact ⟨u, v, events, cost, ranL, ranR, map_owned ownedL, map_owned ownedR⟩

private theorem expandOwnedTiming : OwnedTiming expandSpecification := by
  intro base l r envL envR same profile
  obtain ⟨u, v, events, cost, ranL, ranR, ownedL, ownedR⟩ :=
    expand_timing_owned l r envL envR same profile
  exact ⟨u, v, events, cost, ranL, ranR, map_owned ownedL, map_owned ownedR⟩

theorem hkdf_extract.placedSailEqual (decoders : LinkedDecodeCoverage) :
    Stateless.Equal (extractPlacedSailTransfer decoders).specification.requirements :=
  (extractPlacedSailTransfer decoders).equal hkdf_extract.legacyEqual.referenceAndSafety extractOwnedTiming
    instructionUnits CostedScheduledExecution.erase

theorem hkdf_expand.placedSailEqual (decoders : LinkedDecodeCoverage) :
    Stateless.Equal (expandPlacedSailTransfer decoders).specification.requirements :=
  (expandPlacedSailTransfer decoders).equal hkdf_expand.legacyEqual.referenceAndSafety expandOwnedTiming
    instructionUnits CostedScheduledExecution.erase

end Crypto.HKDFSHA256.RISCV64
