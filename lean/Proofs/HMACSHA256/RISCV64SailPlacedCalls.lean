import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.RISCV64SailText
import Proofs.HMACSHA256.RISCV64SailObserved
import Proofs.RISCV64.SailAcceptedOffsets

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Baseline

set_option maxRecDepth 16384

def LinkedDecodeCoverage : Prop :=
  ∀ (base : Addr) (machine : Machine), ScalarBoard machine → LinkedOtherDecoders base machine

def SailCallPlacement.observedExec {base : Addr} {scope : BorrowScope} {s : CPU}
    {env : MemorySchedule scope.protected} (placed : SailCallPlacement base scope s env)
    (events : List (List Access)) (out : CPU) (actual : Machine) : Prop :=
  LinkedSailRun base env 0 placed.machine s events actual out ∧
    StateAgrees actual out ∧ SystemRegistersAgree placed.machine actual

theorem SailCallPlacement.realize_linked {base : Addr} {scope : BorrowScope} {s out : CPU}
    {env : MemorySchedule scope.protected} {events : List (List Access)}
    (placed : SailCallPlacement base scope s env) (decoders : LinkedDecodeCoverage)
    (run : ScheduledExecution base env 0 s events out)
    (owned : ∀ event ∈ events, ∀ access ∈ event.map memoryEvent, CallAccess scope access) :
    ∃ actual, placed.observedExec events out actual := by
  have path := run.placed_from_text placed.board placed.text placed.placement placed.stable scope
    placed.dataRAM (fun _ shown access member => owned _ shown _ (List.mem_map_of_mem member))
    (decoders base placed.machine placed.board) sha_certificate_at_accepted
  exact path.observed placed.board (fun _ _ => rfl) placed.view

abbrev EntryPlacedSailEnvironment {base : Addr} (call : EntryInvocation base) :=
  Σ env : EntryEnvironment base call.state call.keyExtent call.messageExtent call.capacity,
    SailCallPlacement base (entryBorrow base call.state call.keyExtent call.messageExtent call.capacity)
      call.state env.schedule

abbrev KeyPlacedSailEnvironment {base : Addr} (call : KeyInvocation base) :=
  Σ env : NativeEnvironment (keyBorrow base call.state call.extent) call.state,
    SailCallPlacement base (keyBorrow base call.state call.extent) call.state env.schedule

abbrev FinishPlacedSailEnvironment {base : Addr} (call : FinishInvocation base) :=
  Σ env : NativeEnvironment (finishBorrow base call.state call.extent) call.state,
    SailCallPlacement base (finishBorrow base call.state call.extent) call.state env.schedule

def entryPlacedSailTransfer (decoders : LinkedDecodeCoverage) : PlacedSailTransfer entrySpecification where
  Environment := EntryPlacedSailEnvironment
  lower env := env.1
  execution env := env.2.observedExec
  realize := fun {_base} {_call} env {_events} {_out} run owned =>
    env.2.realize_linked decoders run owned

def keyPlacedSailTransfer (decoders : LinkedDecodeCoverage) : PlacedSailTransfer keySpecification where
  Environment := KeyPlacedSailEnvironment
  lower env := env.1
  execution env := env.2.observedExec
  realize := fun {_base} {_call} env {_events} {_out} run owned =>
    env.2.realize_linked decoders run owned

def finishPlacedSailTransfer (decoders : LinkedDecodeCoverage) : PlacedSailTransfer finishSpecification where
  Environment := FinishPlacedSailEnvironment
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

private theorem entryOwnedTiming : OwnedTiming entrySpecification := by
  intro base l r envL envR same profile
  obtain ⟨s, keyS, msgS, nkS, nmS, capacity, left⟩ := l
  obtain ⟨t, keyT, msgT, nkT, nmT, capT, right⟩ := r
  obtain ⟨sameCap, sameData⟩ := same
  change capacity = capT at sameCap
  subst capT
  obtain ⟨u, v, events, cost, ranL, ranR, ownedL, ownedR⟩ :=
    entry_public_execution_owned left right envL envR sameData profile
  exact ⟨u, v, events, cost, ranL, ranR,
    map_owned (fun e seen a member => (ownedL e seen a member).1),
    map_owned (fun e seen a member => (ownedR e seen a member).1)⟩

private theorem keyOwnedTiming : OwnedTiming keySpecification := by
  intro base l r envL envR same profile
  obtain ⟨sp, link, input, output, offset, count⟩ := same
  obtain ⟨u, v, events, cost, ranL, ranR, ownedL, ownedR⟩ :=
    key_public_execution_owned l.caller r.caller envL envR sp link input output offset count profile
  exact ⟨u, v, events, cost, ranL, ranR,
    map_owned (fun e seen a member => (ownedL e seen a member).1),
    map_owned (fun e seen a member => (ownedR e seen a member).1)⟩

private theorem finishOwnedTiming : OwnedTiming finishSpecification := by
  intro base l r envL envR same profile
  obtain ⟨sp, link, input, key, output, offset, count⟩ := same
  obtain ⟨u, v, events, cost, ranL, ranR, ownedL, ownedR⟩ :=
    finish_public_execution_owned l.caller r.caller envL envR sp link input key output offset count profile
  exact ⟨u, v, events, cost, ranL, ranR,
    map_owned (fun e seen a member => (ownedL e seen a member).1),
    map_owned (fun e seen a member => (ownedR e seen a member).1)⟩

theorem hmac_sha256.placedSailEqual (decoders : LinkedDecodeCoverage) :
    Stateless.Equal (entryPlacedSailTransfer decoders).specification.requirements :=
  (entryPlacedSailTransfer decoders).equal hmac_sha256.legacyEqual.referenceAndSafety entryOwnedTiming
    instructionUnits CostedScheduledExecution.erase

theorem hmac_key.placedSailEqual (decoders : LinkedDecodeCoverage) :
    Stateless.Equal (keyPlacedSailTransfer decoders).specification.requirements :=
  (keyPlacedSailTransfer decoders).equal hmac_key.legacyEqual.referenceAndSafety keyOwnedTiming
    instructionUnits CostedScheduledExecution.erase

theorem hmac_finish.placedSailEqual (decoders : LinkedDecodeCoverage) :
    Stateless.Equal (finishPlacedSailTransfer decoders).specification.requirements :=
  (finishPlacedSailTransfer decoders).equal hmac_finish.legacyEqual.referenceAndSafety finishOwnedTiming
    instructionUnits CostedScheduledExecution.erase

end Crypto.HMACSHA256.RISCV64
