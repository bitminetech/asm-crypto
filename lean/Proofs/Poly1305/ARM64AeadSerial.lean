import Proofs.Poly1305.ARM64AeadOpen

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.Reference (sealedTag sealedCiphertext)

def aeadStepBound {base mode} (call : AeadInvocation base mode) : Nat :=
  2720 + 90 * call.aad.bytes.size + 90 * cipherLength call + 1512 * ((cipherLength call + 63) / 64)

def acceptsTag {base mode} (call : AeadInvocation base mode) : Prop :=
  expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes

instance {base mode} (call : AeadInvocation base mode) : Decidable (acceptsTag call) :=
  inferInstanceAs (Decidable (expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes))

inductive AeadTailTrace {base : Word} : {mode : AeadMode} →
    (call : AeadInvocation base mode) → List InstructionObservation → Prop where
  | seal {call : AeadInvocation base .seal} {events} (output : SealOutputTrace call events) : AeadTailTrace call events
  | opened {call : AeadInvocation base .openPacket} {checked output}
      (tag : VerifyTagTrace call checked (decide (acceptsTag call))) (auth : acceptsTag call)
      (plain : OpenOutputTrace call output) : AeadTailTrace call (checked ++ output)
  | rejected {call : AeadInvocation base .openPacket} {checked}
      (tag : VerifyTagTrace call checked (decide (acceptsTag call))) (auth : ¬ acceptsTag call) : AeadTailTrace call checked

structure AeadAcceptedTrace {base mode} (call : AeadInvocation base mode) (events : List InstructionObservation) : Prop where
  trace : ∃ key cipher aad data length emit tail,
    events = key ++ cipher ++ aad ++ data ++ length ++ emit ++ tail ∧
    AeadKeyTrace call key ∧ CiphertextSetupTrace call cipher ∧ AeadAadTrace call aad ∧
    AeadDataTrace call data ∧ AeadLengthsTrace call length ∧ AeadEmitTrace call emit ∧ AeadTailTrace call tail

structure AeadTrace {base mode} (call : AeadInvocation base mode) (events : List InstructionObservation) : Prop where
  trace : ∃ body,
    events = aeadGateEvents call ++ body ++ aeadLeaveEvents call ∧
    if (gatesRead mode call.text.bytes.size call.capacity).isSome then body = []
    else AeadAcceptedTrace call body

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10500000 in
theorem aead_serial {base mode} (call : AeadInvocation base mode) :
    ∃ out events, AeadReplay base call.cpu events out ∧ events.length ≤ aeadStepBound call ∧ AeadSerial call out ∧ AeadTrace call events := by
  obtain ⟨s, first, run, firstBound, gate, gateTrace⟩ := aead_gates call
  cases accepted : gatesRead mode call.text.bytes.size call.capacity with
  | some status =>
    obtain ⟨out, suffix, execution, tailBound, facts, retTrace⟩ := aead_return call run (rejected_gates call gate accepted)
    exact ⟨out, first ++ suffix, execution, by rw [List.length_append, tailBound]; unfold aeadStepBound; omega, facts, ⟨[], by simp only [gateTrace, retTrace, List.append_nil], by simp [accepted]⟩⟩
  | none =>
    obtain ⟨t, initialization, block, initRun, initBound, initState, keyTrace⟩ := aead_initialize_key call run gate accepted
    have initialized : (first ++ initialization).length ≤ 1100 := by rw [List.length_append]; omega
    have operation : ∃ out suffix ciphertext,
        AeadReplay base call.cpu ((first ++ initialization) ++ suffix) out ∧
        suffix.length ≤ 32 + (if mode = .seal then 1512 * ((cipherLength call + 63) / 64) else 0) ∧
        CiphertextReady base mode call block ciphertext out ∧ CiphertextSetupTrace call suffix := by
      cases mode
      · exact aead_seal_cipher call initRun initState accepted
      · obtain ⟨out, events, ciphertext, replay, bound, ready, observed⟩ := aead_open_ciphertext call initRun initState
        exact ⟨out, events, ciphertext, replay, bound.trans_le (by simp), ready, observed⟩
    obtain ⟨u, cipher, ciphertext, cipherRun, cipherBound, cipherState, cipherTrace⟩ := operation
    obtain ⟨v, associated, aadRun, aadBound, aadPC, aadState, aadTrace⟩ := aead_absorb_aad call cipherRun cipherState accepted
    obtain ⟨w, data, dataRun, dataBound, dataPC, dataState, dataTrace⟩ := aead_absorb_ciphertext call aadRun aadState aadPC accepted
    obtain ⟨x, lengths, lengthsRun, lengthsBound, tagPC, lengthsState, lengthsTrace⟩ :=
      aead_absorb_lengths call dataRun dataState dataPC accepted
    obtain ⟨y, tag, tagRun, tagBound, tagState, tagTrace⟩ := aead_emit_tag call lengthsRun lengthsState tagPC accepted
    let front := first ++ initialization ++ cipher ++ associated ++ data ++ lengths ++ tag
    have total : front.length ≤ 2640 + 90 * call.aad.bytes.size + 90 * cipherLength call +
        (if mode = .seal then 1512 * ((cipherLength call + 63) / 64) else 0) := by
      dsimp only [front]
      simp only [List.length_append] at initialized ⊢
      omega
    change AeadReplay base call.cpu front y at tagRun
    cases mode
    · obtain ⟨ready, suffix, finish, suffixCount, exit, finishTrace⟩ := aead_finish_seal call tagRun tagState accepted
      obtain ⟨out, tail, execution, tailCount, result, retTrace⟩ := aead_return call finish exit
      exact ⟨out, front ++ suffix ++ tail, execution, by
        rw [List.length_append, List.length_append, suffixCount, tailCount]
        unfold aeadStepBound
        change front.length ≤ 2640 + 90 * call.aad.bytes.size + 90 * cipherLength call +
          1512 * ((cipherLength call + 63) / 64) at total
        omega, result, ⟨initialization ++ cipher ++ associated ++ data ++ lengths ++ tag ++ suffix, by
          simp only [front, gateTrace, retTrace, List.append_assoc], by
          simp only [accepted, Option.isSome_none, Bool.false_eq_true, if_false]
          exact ⟨initialization, cipher, associated, data, lengths, tag, suffix, rfl, keyTrace, cipherTrace,
            aadTrace, dataTrace, lengthsTrace, tagTrace, .seal finishTrace⟩⟩⟩
    · obtain ⟨checked, verify, compared, verifyCount, tested, verifyTrace⟩ := aead_verify_tag call tagRun tagState accepted
      have shape := tested.state.openReference rfl
      change ciphertext = sealedCiphertext call.text.bytes at shape
      have authenticated : VerifyTagTrace call verify (decide (acceptsTag call)) := by
        change VerifyTagTrace call verify (decide (expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes))
        rw [← shape]
        exact verifyTrace
      by_cases ok : expectedTag call ciphertext = sealedTag call.text.bytes
      · have passed : acceptsTag call := by
          change expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes
          rwa [← shape]
        obtain ⟨ready, suffix, finish, suffixBound, exit, finishTrace⟩ := aead_finish_open call compared tested accepted ok
        obtain ⟨out, tail, execution, tailCount, result, retTrace⟩ := aead_return call finish exit
        exact ⟨out, front ++ verify ++ suffix ++ tail, execution, by
          rw [List.length_append, List.length_append, List.length_append, verifyCount, tailCount]
          unfold aeadStepBound
          change front.length ≤ 2640 + 90 * call.aad.bytes.size + 90 * cipherLength call + 0 at total
          omega, result, ⟨initialization ++ cipher ++ associated ++ data ++ lengths ++ tag ++ (verify ++ suffix), by
            simp only [front, gateTrace, retTrace, List.append_assoc], by
            simp only [accepted, Option.isSome_none, Bool.false_eq_true, if_false]
            exact ⟨initialization, cipher, associated, data, lengths, tag, verify ++ suffix, rfl, keyTrace, cipherTrace,
              aadTrace, dataTrace, lengthsTrace, tagTrace, .opened authenticated passed finishTrace⟩⟩⟩
      · have rejected : ¬ acceptsTag call := by
          change expectedTag call (sealedCiphertext call.text.bytes) ≠ sealedTag call.text.bytes
          rwa [← shape]
        obtain ⟨out, tail, execution, tailCount, result, retTrace⟩ := aead_return call compared (rejected_tag call tested accepted ok)
        exact ⟨out, front ++ verify ++ tail, execution, by
          rw [List.length_append, List.length_append, verifyCount, tailCount]
          unfold aeadStepBound
          change front.length ≤ 2640 + 90 * call.aad.bytes.size + 90 * cipherLength call + 0 at total
          omega, result, ⟨initialization ++ cipher ++ associated ++ data ++ lengths ++ tag ++ verify, by
            simp only [front, gateTrace, retTrace, List.append_assoc], by
            simp only [accepted, Option.isSome_none, Bool.false_eq_true, if_false]
            exact ⟨initialization, cipher, associated, data, lengths, tag, verify, rfl, keyTrace, cipherTrace,
              aadTrace, dataTrace, lengthsTrace, tagTrace, .rejected authenticated rejected⟩⟩⟩

end Crypto.Poly1305.ARM64
