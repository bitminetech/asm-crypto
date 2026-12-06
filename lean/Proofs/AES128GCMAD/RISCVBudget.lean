import Proofs.AES128GCMAD.RISCVExecution

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (observations observations_length expandBudget encrypt4Budget)
open AES128GHASH.RV64 (GhashOp callCode count)

def authBudget {base : Addr} (call : Invocation base) : Nat :=
  180 + expandBudget + encrypt4Budget + (callCode call.associated.bytes.size).length +
    (callCode (call.sealed.bytes.size - 16)).length + (callCode 16).length

def budget {base : Addr} (call : Invocation base) : Nat :=
  authBudget call + 110 + (344 + encrypt4Budget) * ((call.sealed.bytes.size - 16 + 63) / 64)

private theorem hash_observations_length (ops : List GhashOp) (s : CPU) :
    (AES128GHASH.RV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact congrArg (· + 1) (ih (op.step s))

theorem HashPhase.length {base : Addr} {call : Invocation base} {source : Crypto.Baseline.Region} {resume : Nat}
    {s t : CPU} {setup events : List (List Access)} (phase : HashPhase call source resume s t setup events) :
    events.length = setup.length + (callCode source.bytes).length := by
  obtain ⟨entry, ready, _, equal⟩ := phase.child
  rw [equal, List.length_append, hashEvents, hash_observations_length, count, ready.count]

private theorem lengths_events_length (s : CPU) : (lengthsEvents s).length = 42 := by
  simp only [lengthsEvents, List.length_append, observations_length,
    show lengthValues.length = 4 by decide +kernel, show associatedLengthCode.length = 16 by decide +kernel,
    show ciphertextLengthCode.length = 16 by decide +kernel, show lengthArgs.length = 6 by decide +kernel]

private theorem expansion_count (s : CPU) : (expansionFront s).length ≤ 40 := by
  simp only [expansionFront, guardEvents, capacityEvents, sealedEvents, List.length_append, observations_length,
    show entryCode.length = 22 by decide +kernel, show readCapacityArgs.length = 3 by decide +kernel,
    show expansionArgs.length = 3 by decide +kernel]
  decide +kernel

private theorem expansion_bounded {base : Addr} {call : Invocation base} {s : CPU} {events : List (List Access)}
    (trace : ExpansionTrace call s events) : events.length ≤ 40 + expandBudget := by
  obtain ⟨_, _, _, _, _, exactEvents, bound⟩ := trace.entry
  rw [exactEvents, List.length_append]
  exact Nat.add_le_add (expansion_count _) bound

private theorem authentication_bounded {base : Addr} {call : Invocation base} {s : CPU} {events : List (List Access)}
    (trace : AuthenticationTrace call s events) :
    events.length ≤ 123 + expandBudget + encrypt4Budget + (callCode call.associated.bytes.size).length +
      (callCode (call.sealed.bytes.size - 16)).length + (callCode 16).length := by
  obtain ⟨_, material, _, _, _, front, first, _, _, _, exp, _, _, firstBound, _, _, _, _, _, _, _,
    aad, cipher, lengths, shape⟩ := trace.stages
  have expansionBound := expansion_bounded exp
  rw [shape]
  simp only [List.length_append, aad.length, cipher.length, lengths.length,
    show (aadPayload call).bytes = call.associated.bytes.size from rfl,
    show (ciphertextPayload call).bytes = call.sealed.bytes.size - 16 from rfl,
    show (workSlot call.cpu 784 16).bytes = 16 from rfl, observations_length,
    show cursorArgs.length = 2 by decide +kernel, show associatedArgs.length = 8 by decide +kernel,
    show authenticationArgs.length = 5 by decide +kernel, lengths_events_length]
  omega

private theorem tag_bounded {base : Addr} {call : Invocation base} {s : CPU} {events : List (List Access)}
    (trace : CheckedTrace call s events) : events.length ≤ authBudget call := by
  obtain ⟨_, _, auth, _, detail, _, _, shape⟩ := trace.parts
  have bound := authentication_bounded detail
  rw [shape]
  simp only [List.length_append, observations_length, show expectedTagOps.length = 6 by decide +kernel,
    show tagCompareCode.length = 50 by decide +kernel, authBudget]
  omega

theorem InvocationTrace.bounded {base : Addr} {call : Invocation base} {events : List (List Access)}
    (trace : InvocationTrace call events) : events.length ≤ budget call := by
  cases trace with
  | short =>
    simp only [shortEvents, List.length_append, observations_length,
      show entryCode.length = 22 by decide +kernel, show returnCode.length = 15 by decide +kernel,
      budget, authBudget, List.length_cons, List.length_nil]
    omega
  | small =>
    simp only [smallEvents, smallTail, capacityEvents, sealedEvents, List.length_append, observations_length,
      show entryCode.length = 22 by decide +kernel, show readCapacityArgs.length = 3 by decide +kernel,
      show returnCode.length = 15 by decide +kernel, budget, authBudget]
    split <;> simp only [List.length_cons, List.length_nil, observations_length] <;> omega
  | wrong _ _ _ _ checked =>
    have bound := tag_bounded checked
    simp only [List.length_append, observations_length, show returnCode.length = 15 by decide +kernel, budget]
    omega
  | openMessage _ _ _ opened =>
    obtain ⟨_, _, _, _, _, checked, _, _, _, _, _, _, _, ctrBound, _, _, shape⟩ := opened.stages
    have bound := tag_bounded checked
    rw [shape]
    simp only [List.length_append, observations_length, show decipherArgs.length = 7 by decide +kernel,
      show plaintextHeaderOps.length = 4 by decide +kernel, show returnCode.length = 15 by decide +kernel, budget]
    omega

end Crypto.AES128GCMAD.RISCV64
