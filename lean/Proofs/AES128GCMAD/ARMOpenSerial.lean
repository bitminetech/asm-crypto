import Proofs.AES128GCMAD.ARMOpenReturn
import Proofs.AES128GCMAD.ARMDecipherPublic
import Proofs.AES128GCMAD.ARMRejectPublic
import Proofs.AES128CTR.ARM64PlatformFrame

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
open Crypto.AES128GCMAE.ARM64 (Addr entryCapacity workspaceBase)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved checkPlatformImage ctr_platform_image fetched_platform_frame ctrXorBudget)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
private theorem image_platform (base : Addr) (routine : Image) : checkPlatformImage (imageAt base routine) = true := by
  cases routine with
  | wrapper => change checkPlatformImage (imageAt 0#64 .wrapper) = true; decide +kernel
  | cipher child => exact ctr_platform_image child (aesBase base)
  | hash => change checkPlatformImage (imageAt 0#64 .hash) = true; decide +kernel

theorem platform_frame {base : Addr} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events out) : RegisterFrame platformReserved s out := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step before _ _ routine _ _ _ site _ _ rest =>
    exact (fetched_platform_frame (image_platform base routine) site).trans rest

def budget {base : Addr} (call : Invocation base) : Nat :=
  authenticationBudget call + ctrXorBudget (payloadCount call) + 32

theorem leave_visit_length {base : Addr} (call : Invocation base) : (leaveEvents call).length = 8 := rfl

theorem leave_visit_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) : leaveEvents a = leaveEvents b := by
  unfold leaveEvents
  rw [workspace_public same, same.registers .lr (by simp)]

def headerVisit {base : Addr} (call : Invocation base) : List InstructionObservation :=
  openedHeaderEvents (base + 0x178#64) (workspaceBase call.cpu) (call.cpu.readReg64 .x4)

structure OpenTrace {base : Addr} (call : Invocation base) (events : List InstructionObservation) : Prop where
  phases : ∃ guard entry auth ctr, AuthenticationTrace call auth ∧ DecipherEntry call guard entry ∧
    DecipherTrace (base := base) entry ctr ∧ ctr.length ≤ ctrXorBudget (payloadCount call) ∧
    events = ((((auth ++ decipherVisit base (workspaceBase call.cpu)) ++ ctr) ++ headerVisit call) ++ leaveEvents call)

theorem OpenTrace.bounded {base : Addr} {call : Invocation base} {events : List InstructionObservation}
    (trace : OpenTrace call events) : events.length ≤ budget call := by
  obtain ⟨_, _, _, _, auth, _, _, ctr, observed⟩ := trace.phases
  have a := auth.bounded
  have setup : (decipherVisit base (workspaceBase call.cpu)).length = 7 := rfl
  have header : (headerVisit call).length = 4 := rfl
  rw [observed]
  simp only [List.length_append, setup, header, leave_visit_length, budget]
  omega

theorem OpenTrace.same_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (agreed : tagAccepted a ↔ tagAccepted b) {left right : List InstructionObservation}
    (first : OpenTrace a left) (second : OpenTrace b right) : left = right := by
  obtain ⟨_, _, _, _, authA, placedA, ctrA, _, obsA⟩ := first.phases
  obtain ⟨_, _, _, _, authB, placedB, ctrB, _, obsB⟩ := second.phases
  rw [obsA, obsB, authA.same_observations same agreed authB, decipher_public_trace same placedA placedB ctrA ctrB,
    leave_visit_public same]
  unfold headerVisit
  rw [workspace_public same, same.registers .x4 (by simp)]

set_option maxRecDepth 12500 in
theorem opened_native {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) (matched : tagAccepted call) :
    ∃ events out, LinkedExecution (imageAt base) call.cpu events out ∧ Result call out ∧ OpenTrace call events := by
  obtain ⟨authEvents, _, auth, gate, authTrace⟩ := authenticate_gate call hasTag room
  obtain ⟨setupEvents, child, setup, placed, setupTrace⟩ := place_decipher call auth gate matched
  have throughSetup := auth.append setup
  obtain ⟨ctrEvents, _, ctr, decrypted, ctrTrace, ctrBound⟩ := decipher_payload call throughSetup gate placed room
  have throughCtr := throughSetup.append ctr
  obtain ⟨headerEvents, header, written, headerTrace⟩ := write_opened_header call throughCtr decrypted room
  have throughHeader := throughCtr.append header
  obtain ⟨returnEvents, out, returned, result, returnTrace⟩ := opened_return call throughHeader decrypted written hasTag room matched
  refine ⟨_, out, throughHeader.append returned, result, ⟨_, child, authEvents, ctrEvents, authTrace, placed, ctrTrace, ctrBound, ?_⟩⟩
  change ((((authEvents ++ setupEvents) ++ ctrEvents) ++ headerEvents) ++ returnEvents) = _
  rw [setupTrace, headerTrace, returnTrace]
  rfl

theorem wrong_native {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) (wrong : ¬ tagAccepted call) :
    ∃ events out, LinkedExecution (imageAt base) call.cpu (events ++ leaveEvents call) out ∧
      Result call out ∧ AuthenticationTrace call events := by
  obtain ⟨events, _, auth, gate, authTrace⟩ := authenticate_gate call hasTag room
  obtain ⟨_, out, returned, result, returnTrace⟩ := wrong_tag_return call auth gate hasTag room wrong
  rw [returnTrace] at returned
  exact ⟨events, out, auth.append returned, result, authTrace⟩

theorem native_result {base : Addr} (call : Invocation base) :
    ∃ events out, LinkedExecution (imageAt base) call.cpu events out ∧ Result call out ∧ events.length ≤ budget call := by
  by_cases rejected : call.sealed.bytes.size < 16 ∨ (entryCapacity call.cpu).toNat < 24 + payloadCount call
  · obtain ⟨replay, result⟩ := guard_exit_public call rejected
    have front := entry_visit_bounded call
    refine ⟨_, _, replay, result, ?_⟩
    simp only [List.length_append, leave_visit_length, budget]
    omega
  have hasTag : 16 ≤ call.sealed.bytes.size := Nat.le_of_not_gt (fun short => rejected (.inl short))
  have room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat := Nat.le_of_not_gt (fun small => rejected (.inr small))
  by_cases matched : tagAccepted call
  · obtain ⟨events, out, run, result, trace⟩ := opened_native call hasTag room matched
    exact ⟨events, out, run, result, trace.bounded⟩
  · obtain ⟨_, out, run, result, trace⟩ := wrong_native call hasTag room matched
    have front := trace.bounded
    refine ⟨_, out, run, result, ?_⟩
    simp only [List.length_append, leave_visit_length, budget]
    omega

theorem native_geometry {base : Addr} (call : Invocation base) :
    ∃ events out, LinkedExecution (imageAt base) call.cpu events out ∧ Result call out ∧
      RegisterFrame platformReserved call.cpu out ∧ events.length ≤ budget call ∧
      ∀ e ∈ events, CallAccess call.scope (observedAccessEvent e) := by
  obtain ⟨events, out, trace, result, bound⟩ := native_result call
  exact ⟨events, out, trace, result, platform_frame trace, bound, trace.borrowed_accesses call.permissions⟩

theorem native_pair {base : Addr} (a b : Invocation base) (same : SamePublic a b) :
    ∃ events outA outB, LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB := by
  by_cases rejected : a.sealed.bytes.size < 16 ∨ (entryCapacity a.cpu).toNat < 24 + payloadCount a
  · have rejectedB : b.sealed.bytes.size < 16 ∨ (entryCapacity b.cpu).toNat < 24 + payloadCount b := by
      simpa only [payloadCount, same.sealedCount, same.capacity] using rejected
    have first := (guard_exit_public a rejected).1
    have second := (guard_exit_public b rejectedB).1
    rw [← entry_visit_public same, ← leave_visit_public same] at second
    exact ⟨_, _, _, first, second⟩
  have enoughA : 16 ≤ a.sealed.bytes.size := Nat.le_of_not_gt (fun short => rejected (.inl short))
  have roomA : 24 + payloadCount a ≤ (entryCapacity a.cpu).toNat := Nat.le_of_not_gt (fun small => rejected (.inr small))
  have enoughB := same.sealedCount ▸ enoughA
  have roomB : 24 + payloadCount b ≤ (entryCapacity b.cpu).toNat := by
    simpa only [payloadCount, same.sealedCount, same.capacity] using roomA
  have tags := authentication_tag_public same enoughA roomA
  by_cases matched : tagAccepted a
  · obtain ⟨_, outA, first, _, obsA⟩ := opened_native a enoughA roomA matched
    obtain ⟨_, outB, second, _, obsB⟩ := opened_native b enoughB roomB (tags.mp matched)
    rw [← obsA.same_observations same tags obsB] at second
    exact ⟨_, outA, outB, first, second⟩
  · obtain ⟨_, outA, first, _, obsA⟩ := wrong_native a enoughA roomA matched
    obtain ⟨_, outB, second, _, obsB⟩ := wrong_native b enoughB roomB (fun h => matched (tags.mpr h))
    rw [← obsA.same_observations same tags obsB, ← leave_visit_public same] at second
    exact ⟨_, outA, outB, first, second⟩

#print axioms native_geometry
#print axioms native_pair

end Crypto.AES128GCMAD.ARM64
