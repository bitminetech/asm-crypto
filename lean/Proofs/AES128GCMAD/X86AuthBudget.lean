import Proofs.AES128GCMAD.X86AuthTiming
import Proofs.AES128GCMAE.X86HashCompose

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.AES128GCMAE.X86_64 (static_length associatedAccesses lengthAccesses)
open AES128GHASH.X86_64 (inputRegion callCode count)

def authBudget {base : Val} (call : Invocation base) : Nat :=
  28 + (callCode call.associated.bytes.size).length +
    (callCode (call.sealed.bytes.size - 16)).length + (callCode 16).length

private theorem AuthTrace.count {base : Val} {call : Invocation base} {site : HashSite} {out : Cpu} {events : List Event}
    (trace : AuthTrace call site out events) :
    events.length = (site.setupEvents call).length + 1 + (callCode (site.input call).bytes).length := by
  obtain ⟨ready, _, input, phase, shape⟩ := trace.phase
  obtain ⟨_, _, _, seen, _, inside, _, _, native, happened⟩ := phase.replay
  have exactCount : (AES128GHASH.X86_64.count (step site.call.instruction ready)).toNat = (site.input call).bytes :=
    congrArg Region.bytes (inside.trans input)
  rw [shape, List.length_append, happened, List.length_cons, native.count, exactCount]
  omega

private theorem aad_setup_size {base : Val} (call : Invocation base) : (HashSite.aad.setupEvents call).length = 6 := by
  rw [HashSite.setupEvents, static_length]
  change min associatedArgs.length 6 = 6
  decide +kernel

private theorem text_setup_size {base : Val} (call : Invocation base) : (HashSite.ciphertext.setupEvents call).length = 6 := by
  rw [HashSite.setupEvents, static_length]
  change min authenticationArgs.length 6 = 6
  decide +kernel

private theorem length_setup_size {base : Val} (call : Invocation base) : (HashSite.lengths.setupEvents call).length = 13 := by
  rw [HashSite.setupEvents, static_length]
  change min lengthArgs.length 13 = 13
  decide +kernel

theorem AuthenticationTrace.count {base : Val} {call : Invocation base} {out : Cpu} {events : List Event}
    (trace : AuthenticationTrace call out events) : events.length = authBudget call := by
  obtain ⟨_, _, _, _, _, aad, text, len, shape⟩ := trace.phases
  rw [shape, List.length_append, List.length_append, aad.count, text.count, len.count,
    aad_setup_size, text_setup_size, length_setup_size, authBudget]
  change (6 + 1 + (callCode call.associated.bytes.size).length +
    (6 + 1 + (callCode (call.sealed.bytes.size - 16)).length)) +
    (13 + 1 + (callCode 16).length) = _
  omega

end Crypto.AES128GCMAD.X86_64
