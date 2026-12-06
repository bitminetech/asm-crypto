import Proofs.AES128GCMAE.ARMReturnAccepted
import Proofs.AES128GCMAE.ARMEncodedOutput

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Poly1305.ARM64 (localInstruction checkStraightLine_permitted)
open Crypto.Reference (gcmRequired gcmAE_accept)
open Crypto.AES128CTR.ARM64 (expandBudget encrypt4Budget ctrXorBudget ctrFrameLeaveEvents)
open Crypto.HMACSHA256 (regionSlice)

def budget {base : Addr} (call : Invocation base) : Nat :=
  99 + expandBudget + encrypt4Budget + ctrXorBudget call.plaintext.bytes.size +
    AES128GHASH.ARM64.budget call.associated.bytes.size + AES128GHASH.ARM64.budget call.plaintext.bytes.size +
    AES128GHASH.ARM64.budget 16

theorem budget_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) : budget a = budget b := by
  simp only [budget, same.inputCount, same.aadCount]

def acceptedTail {base : Addr} (call : Invocation base) : List InstructionObservation :=
  writebackEvents (base + 0x138#64) (workspaceBase call.cpu) (call.cpu.readReg64 .x4) (tagRegion call).base ++
    ctrFrameLeaveEvents (base + 0x16c#64) (workspaceBase call.cpu) (call.cpu.readReg64 .lr) locals

theorem accepted_tail_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) : acceptedTail a = acceptedTail b := by
  simp only [acceptedTail, tagRegion, regionSlice, outputBuffer]
  rw [workspace_public same, same.inputCount, same.registers .x4 (by simp), same.registers .lr (by simp)]

structure AcceptedTrace {base : Addr} (call : Invocation base) (events : List InstructionObservation) : Prop where
  body : ∃ obs mid, AcceptedBodyTrace call obs mid ∧ events = obs ++ acceptedTail call

theorem AcceptedTrace.same_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {left right : List InstructionObservation} (first : AcceptedTrace a left) (second : AcceptedTrace b right) : left = right := by
  obtain ⟨_, _, x, firstObs⟩ := first.body
  obtain ⟨_, _, y, secondObs⟩ := second.body
  rw [firstObs, secondObs, x.same_observations same y, accepted_tail_public same]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
theorem accepted_native {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    ∃ events out, LinkedExecution (imageAt base) call.cpu events out ∧ Result call out ∧
      events.length ≤ budget call ∧ AcceptedTrace call events := by
  obtain ⟨beforeObs, body, before, bodyPC, hashed, bodyBound, bodyTrace⟩ := authenticated_encryption_body call room
  obtain ⟨writeObs, wrote, written, writeBound, writeTrace⟩ := write_output call before bodyPC hashed room
  have history := before.append wrote
  obtain ⟨returnObs, returned, finished, returnBound, returnTrace⟩ := successful_return call history hashed written room
  have agreed : call.reference = (0, some (sealedValue call)) ∧ (sealedValue call).WellFormed :=
    gcmAE_accept call.key call.iv call.plaintext call.associated (entryCapacity call.cpu).toNat room
  refine ⟨_, _, history.append returned, ⟨finished.abi, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [agreed.1]
    exact finished.status
  · intro value encoded
    rw [agreed.1] at encoded
    have eq := Option.some.inj encoded
    subst value
    refine ⟨agreed.2, call.capacity, ?_⟩
    rw [finished.memory]
    exact output_encoded call hashed room
  · intro p _ offStack away
    rw [finished.memory]
    exact successful_memory_frame call hashed room p offStack (by simpa only [success_written call room] using away)
  · simp only [List.length_append, budget]
    omega
  · refine ⟨beforeObs, body, bodyTrace, ?_⟩
    change (beforeObs ++ writeObs) ++ returnObs = _
    rw [List.append_assoc, writeTrace, returnTrace]
    rfl

set_option maxRecDepth 9000 in
theorem native_geometry {base : Addr} (call : Invocation base) :
    ∃ events out, LinkedExecution (imageAt base) call.cpu events out ∧ Result call out ∧ events.length ≤ budget call := by
  by_cases short : (entryCapacity call.cpu).toNat < gcmRequired call.plaintext
  · obtain ⟨events, out, run, result, _⟩ := reject_native call short
    have admitted : (rejectPath (decide ((entryCapacity call.cpu).toNat < 40))).all localInstruction = true := by
      simp only [rejectPath, List.all_append, capacity_path_permitted, checkStraightLine_permitted reject_path_bound.2.2, Bool.and_self]
    refine ⟨events, out, replay_linked (imageAt := imageAt base) (routine := .wrapper) run admitted, result, ?_⟩
    have count (shortHeader : Bool) : (rejectPath shortHeader).length ≤ 28 := by cases shortHeader <;> decide +kernel
    rw [run.event_count]
    have limited : 28 ≤ budget call := by unfold budget; omega
    exact (count _).trans limited
  · obtain ⟨events, out, run, result, bounded, _⟩ := accepted_native call (Nat.le_of_not_gt short)
    exact ⟨events, out, run, result, bounded⟩

#print axioms native_geometry
end Crypto.AES128GCMAE.ARM64
