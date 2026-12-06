import Proofs.AES128GCMAD.ARMAuthGate
import Proofs.AES128CTR.ARM64ExpandReplay

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters expand_call_public_trace encrypt4_public_trace expandBudget encrypt4Budget)
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase entryCapacity inputBuffer)
open Crypto.Reference (gcmAD_accept gcmAD_wrongTag)

theorem expansion_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} {left right : List InstructionObservation} (x : ExpansionTrace a s left) (y : ExpansionTrace b t right) :
    left = right := by
  have stack := workspace_public same
  have args : PublicRegisters [0#5, 1#5, 30#5] (scheduleCallee s) (scheduleCallee t) := by
    refine ⟨x.pc.trans y.pc.symm, x.stack.trans (stack.trans y.stack.symm), ?_⟩
    intro r kept
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kept
    rcases kept with rfl | rfl | rfl
    · exact x.keyArg.trans ((same.registers .x0 (by simp)).trans y.keyArg.symm)
    · exact x.destination.trans (stack.trans y.destination.symm)
    · exact x.returns.trans y.returns.symm
  have agree := expand_call_public_trace a.key b.key args x.pc x.access y.access x.keyBytes y.keyBytes x.live y.live x.image y.image
  rw [x.visit, y.visit, stack, agree]
theorem block_cipher_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} {xs ys : List InstructionObservation} (left : BlockCipherTrace a s xs) (right : BlockCipherTrace b t ys) :
    xs = ys := by
  have stack := workspace_public same
  have args : PublicRegisters [0#5, 1#5, 30#5] (blockCaller s) (blockCaller t) := by
    refine ⟨left.pc.trans right.pc.symm, left.stack.trans (stack.trans right.stack.symm), ?_⟩
    intro r held
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl
    · exact left.schedule.trans (stack.trans right.schedule.symm)
    · exact left.data.trans ((congrArg (· + 704#64) stack).trans right.data.symm)
    · exact left.returns.trans right.returns.symm
  have agree := encrypt4_public_trace args left.pc left.frame right.frame left.access right.access
    left.live right.live left.image right.image
  rw [left.visit, right.visit, stack, agree]

theorem OpeningSetupTrace.same_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {left right : List InstructionObservation} (first : OpeningSetupTrace a left) (second : OpeningSetupTrace b right) : left = right := by
  obtain ⟨_, _, _, _, expandA, cipherA, _, _, obsA⟩ := first.phases
  obtain ⟨_, _, _, _, expandB, cipherB, _, _, obsB⟩ := second.phases
  rw [obsA, obsB, entry_visit_public same, expansion_public same expandA expandB, block_cipher_public same cipherA cipherB,
    workspace_public same, same.registers .x1 (by simp)]

theorem AuthenticatedBodyTrace.same_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {left right : List InstructionObservation} (first : AuthenticatedBodyTrace a left) (second : AuthenticatedBodyTrace b right) : left = right := by
  obtain ⟨_, _, _, _, openingA, aadA, cipherA, lengthA, obsA⟩ := first.phases
  obtain ⟨_, _, _, _, openingB, aadB, cipherB, lengthB, obsB⟩ := second.phases
  rw [obsA, obsB, openingA.same_observations same openingB, aadA.same_observations same aadB,
    cipherA.same_observations same cipherB, lengthA.same_observations same lengthB]

theorem valid_tag_outcome {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (entryCapacity call.cpu).toNat) :
    tagAccepted call ↔ call.reference.1 = 0 := by
  by_cases agreed : tagAccepted call
  · have accept := (gcmAD_accept call.key call.iv call.sealed call.associated (entryCapacity call.cpu).toNat hasTag room agreed).1
    have result : call.reference.1 = 0 := congrArg Prod.fst accept
    exact ⟨fun _ => result, fun _ => agreed⟩
  · have reject := gcmAD_wrongTag call.key call.iv call.sealed call.associated (entryCapacity call.cpu).toNat hasTag room agreed
    have result : call.reference.1 = 3 := congrArg Prod.fst reject
    exact ⟨fun impossible => (agreed impossible).elim, fun impossible => (by decide : 3 ≠ 0) (result.symm.trans impossible) |>.elim⟩

theorem authentication_tag_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (hasTag : 16 ≤ a.sealed.bytes.size) (room : 24 + (a.sealed.bytes.size - 16) ≤ (entryCapacity a.cpu).toNat) :
    tagAccepted a ↔ tagAccepted b := by
  have hasTagB : 16 ≤ b.sealed.bytes.size := by rwa [← same.sealedCount]
  have roomB : 24 + (b.sealed.bytes.size - 16) ≤ (entryCapacity b.cpu).toNat := by rwa [← same.sealedCount, ← same.capacity]
  exact (valid_tag_outcome a hasTag room).trans (same.tagOutcome.trans (valid_tag_outcome b hasTagB roomB).symm)

theorem AuthenticationTrace.same_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (agreed : tagAccepted a ↔ tagAccepted b) {left right : List InstructionObservation}
    (first : AuthenticationTrace a left) (second : AuthenticationTrace b right) : left = right := by
  obtain ⟨_, bodyA, obsA⟩ := first.body
  obtain ⟨_, bodyB, obsB⟩ := second.body
  rw [obsA, obsB, bodyA.same_observations same bodyB]
  unfold tagVisit suppliedAddress inputBuffer
  rw [workspace_public same, same.registers .x2 (by simp), same.sealedOffset, same.sealedCount]
  by_cases verified : tagAccepted a
  · simp only [if_pos verified, if_pos (agreed.mp verified)]
  · simp only [if_neg verified, if_neg (fun h => verified (agreed.mpr h))]

def authenticationBudget {base : Addr} (call : Invocation base) : Nat :=
  98 + expandBudget + encrypt4Budget + AES128GHASH.ARM64.budget call.associated.bytes.size +
    AES128GHASH.ARM64.budget (call.sealed.bytes.size - 16) + AES128GHASH.ARM64.budget 16

theorem AuthenticationTrace.bounded {base : Addr} {call : Invocation base} {events : List InstructionObservation}
    (trace : AuthenticationTrace call events) : events.length ≤ authenticationBudget call := by
  obtain ⟨_, body, obs⟩ := trace.body
  obtain ⟨_, _, _, _, opening, aad, ciphertext, lengths, split⟩ := body.phases
  have initial := opening.bounded
  have a := aad.bounded
  have c := ciphertext.bounded
  have len := lengths.bounded
  have compared : (tagVisit call).length = 13 := rfl
  rw [obs, split]
  simp only [List.length_append, authenticationBudget, compared]
  simp only [hashSize] at a c len
  omega

end Crypto.AES128GCMAD.ARM64
