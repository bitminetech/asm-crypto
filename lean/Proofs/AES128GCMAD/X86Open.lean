import Proofs.AES128GCMAD.X86AuthBudget
import Proofs.AES128GCMAD.X86BodyTiming
import Proofs.AES128GCMAD.X86GuardTiming

namespace Crypto.AES128GCMAD.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (staticEvents returnCode)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (observations observations_length caller_return_public)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperStack wrapperOutputCapacity static_length)
open Crypto.AES128GCMAD.ARM64 (suppliedAddress)
open Crypto.Reference (gcmAD_accept gcmAD_wrongTag)

def tagEvents {base : Val} (call : Invocation base) : List Event :=
  staticEvents (wrapperPC base 0x1af) combineTag (combinedAccesses (wrapperStack call.cpu)) ++
    staticEvents (wrapperPC base 0x1cf) (tagDifference ++ [tagBranch])
      (tagCheckAccesses (call.cpu.regs.get .rdx) (suppliedAddress (call.cpu.regs.get .rdx) call.sealed))

private theorem tag_events_length {base : Val} (call : Invocation base) : (tagEvents call).length = 11 := by
  rw [tagEvents, List.length_append, static_length, static_length]
  change min combineTag.length 4 + min (tagDifference ++ [tagBranch]).length 7 = 11
  decide +kernel

private theorem tag_events_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    tagEvents a = tagEvents b := by
  simp only [tagEvents, common_workspace same, suppliedAddress, same.registers .rdx (by simp), same.inputOffset, same.inputCount]

def budget {base : Val} (call : Invocation base) : Nat :=
  51 + setupBudget + authBudget call + ctrBudget (call.sealed.bytes.size - 16)

inductive OpenTailTrace {base : Val} (call : Invocation base) : List Event → Prop where
  | accepted {events} : matched call → AcceptedTailTrace call events → OpenTailTrace call events
  | rejected {s} : ¬matched call → s.rip = wrapperPC base exitOffset → s.ms = none →
      s.regs.get .rsp = wrapperStack call.cpu → OpenTailTrace call (observations (returnCode 824#64 7) s)

structure OpenTrace {base : Val} (call : Invocation base) (events : List Event) : Prop where
  phases : ∃ (auth : Cpu) (prepare hash tail : List Event), FirstMaterialTrace call prepare ∧
    AuthenticationTrace call auth hash ∧ OpenTailTrace call tail ∧
    events = (((throughLengthEvents call.cpu ++ prepare) ++ hash) ++ tagEvents call) ++ tail

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem run_open {base : Val} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ out events, LinkedReplay (family base) call.authority call.cpu events out ∧ Result call out ∧
      events.length ≤ budget call ∧ OpenTrace call events := by
  obtain ⟨guards, ready, pos⟩ := ready_for_auth call hasTag room
  obtain ⟨prepareEvents, expanded, setup, material, prepCost, prepTrace⟩ := first_material call guards ready pos
  have throughSetup := guards.append setup
  obtain ⟨hashed, hashEvents, auth, atTag, hashState, hashTrace⟩ := authenticate call throughSetup material
  have throughAuth := throughSetup.append auth
  obtain ⟨combine, tag⟩ := combine_tag call throughAuth atTag hashState
  obtain ⟨check, tested⟩ := test_tag call (throughAuth.append combine) tag hasTag
  have tags := combine.append check
  have prelude := throughAuth.append tags
  have maxPrelude : (((throughLengthEvents call.cpu ++ prepareEvents) ++ hashEvents) ++ tagEvents call).length ≤
      33 + setupBudget + authBudget call := by
    rw [List.length_append, List.length_append, List.length_append, guards_length, hashTrace.count, tag_events_length]
    omega
  have join {events : List Event} (bound : events.length ≤ 18 + ctrBudget (call.sealed.bytes.size - 16)) :
      ((((throughLengthEvents call.cpu ++ prepareEvents) ++ hashEvents) ++ tagEvents call) ++ events).length ≤ budget call := by
    rw [List.length_append, budget]
    omega
  by_cases yes : matched call
  · obtain ⟨out, _, tail, correct, cost, trace⟩ := accepted_tail call prelude tested hasTag room yes
    exact ⟨out, _, prelude.append tail, correct, join cost, ⟨hashed, _, _, _, prepTrace, hashTrace, .accepted yes trace, rfl⟩⟩
  · obtain ⟨tail, correct⟩ := wrong_tag_result call prelude tested hasTag room yes
    have pc : _ := tested.pc
    rw [if_neg yes] at pc
    have cost (s : Cpu) : (observations (returnCode 824#64 7) s).length ≤ 18 + ctrBudget (call.sealed.bytes.size - 16) := by
      rw [observations_length, show (returnCode 824#64 7).length = 8 from rfl]
      omega
    exact ⟨_, _, prelude.append tail, correct, join (cost _),
      ⟨hashed, _, _, _, prepTrace, hashTrace, .rejected yes pc tested.state.live tested.state.stack, rfl⟩⟩

private theorem matched_status {base : Val} (call : Invocation base)
    (hasTag : 16 ≤ call.sealed.bytes.size) (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    matched call ↔ call.reference.1 = 0 := by
  constructor
  · intro hit
    exact congrArg Prod.fst (gcmAD_accept call.key call.iv call.sealed call.associated _ hasTag room hit).1
  · intro status
    by_contra missed
    have eq : call.reference = (3, none) := gcmAD_wrongTag _ _ _ _ _ hasTag room missed
    rw [eq] at status
    omega

theorem OpenTrace.same_observations {base : Val} {a b : Invocation base} {left right : List Event}
    (same : SamePublic a b) (first : OpenTrace a left) (second : OpenTrace b right)
    (tagA : 16 ≤ a.sealed.bytes.size) (tagB : 16 ≤ b.sealed.bytes.size)
    (roomA : 24 + (a.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : 24 + (b.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity b.cpu).toNat) : left = right := by
  obtain ⟨_, _, _, tailEventsA, prepA, authA, tailA, eqA⟩ := first.phases
  obtain ⟨_, _, _, tailEventsB, prepB, authB, tailB, eqB⟩ := second.phases
  have validity : matched a ↔ matched b :=
    (matched_status a tagA roomA).trans (same.tagOutcome.trans (matched_status b tagB roomB).symm)
  have tail : tailEventsA = tailEventsB := by
    cases tailA with
    | accepted hitA traceA =>
      cases tailB with
      | accepted _ traceB => exact traceA.same_observations same traceB roomA roomB
      | rejected missB _ _ _ => exact False.elim (missB (validity.mp hitA))
    | rejected missA pcA liveA stackA =>
      cases tailB with
      | accepted hitB _ => exact False.elim (missA (validity.mpr hitB))
      | rejected _ pcB liveB stackB =>
        exact caller_return_public 824#64 7 (pcA.trans pcB.symm)
          (stackA.trans ((common_workspace same).trans stackB.symm)) liveA liveB
  have hdrA : 24 ≤ (wrapperOutputCapacity a.cpu).toNat := by omega
  have hdrB : 24 ≤ (wrapperOutputCapacity b.cpu).toNat := by omega
  rw [eqA, eqB, through_length_public same tagA tagB hdrA hdrB, prepA.same_observations same prepB,
    authA.same_observations same authB, tag_events_public same, tail]

end Crypto.AES128GCMAD.X86_64
