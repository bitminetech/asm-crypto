import Proofs.AES128GCMAE.RISCVAcceptedReturn

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (observations observations_length expandBudget)
open AES128GHASH.RV64 (GhashOp callCode count)

def bodyBudget (associated plaintext : Nat) : Nat :=
  29 + expandBudget + encryptPrefixBudget plaintext + 8 + (callCode associated).length +
    5 + (callCode plaintext).length + 42 + (callCode 16).length

def budget {base : Addr} (call : Invocation base) : Nat :=
  max 41 (bodyBudget call.associated.bytes.size call.plaintext.bytes.size + 42 + 15)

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

theorem lengths_events_length (s : CPU) : (lengthsEvents s).length = 42 := by
  simp only [lengthsEvents, List.length_append, observations_length,
    show lengthValues.length = 4 by decide +kernel, show associatedLengthCode.length = 16 by decide +kernel,
    show ciphertextLengthCode.length = 16 by decide +kernel, show lengthArgs.length = 6 by decide +kernel]

theorem writeback_events_length (s : CPU) : (writebackEvents s).length = 42 := by
  simp only [writebackEvents, List.length_append, observations_length,
    show tagOperands.length = 7 by decide +kernel, show (storeLeWord 5 0).length = 15 by decide +kernel,
    show (storeLeWord 6 8).length = 15 by decide +kernel, show writeHeader.length = 5 by decide +kernel]

theorem return_events_length (s : CPU) : (observations returnCode s).length = 15 := by
  rw [observations_length]
  decide +kernel

theorem expansion_events_length {base : Addr} {call : Invocation base} {s : CPU} {events : List (List Access)}
    (trace : ExpansionTrace call s events) : events.length ≤ 29 + expandBudget := by
  obtain ⟨entry, _, _, _, _, exactEvents, bound⟩ := trace.entry
  have guardRange := (guard_native call).2
  simp only [exactEvents, expansionFront, List.length_append, observations_length,
    show expansionArgs.length = 3 by decide +kernel]
  omega

theorem BodyTrace.bounded {base : Addr} {call : Invocation base} {s : CPU} {events : List (List Access)}
    (trace : BodyTrace call s events) :
    events.length ≤ bodyBudget call.associated.bytes.size call.plaintext.bytes.size := by
  obtain ⟨_, _, _, _, _, front, gcm, aad, ciphertext, sizes, expTrace, encTrace, _, _, _, _, _, aadTrace, textTrace, sizeTrace, shape⟩ :=
    trace.stages
  have head := expansion_events_length expTrace
  have middle := encTrace.bounded
  rw [shape]
  simp only [List.length_append, aadTrace.length, textTrace.length, sizeTrace.length,
    show (aadPayload call).bytes = call.associated.bytes.size from rfl,
    show (ciphertextPayload call).bytes = call.plaintext.bytes.size from rfl,
    show (workSlot call.cpu 784 16).bytes = 16 from rfl,
    observations_length, show associatedArgs.length = 8 by decide +kernel,
    show authenticationArgs.length = 5 by decide +kernel, lengths_events_length, bodyBudget]
  omega

end Crypto.AES128GCMAE.RISCV64
