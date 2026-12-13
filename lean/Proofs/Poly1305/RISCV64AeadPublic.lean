import Proofs.Poly1305.RISCV64AeadTagPath

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline Crypto.Reference
open Crypto.RISCV64 (Access)

/-- Addresses and byte-list metadata are public. A valid opening discloses
the comparison result that determines whether plaintext is written. -/
structure AeadPublic {base mode} (a b : AeadInvocation base mode) (release : Bool) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5
  key : (aeadKey a.cpu).base = (aeadKey b.cpu).base
  nonce : (aeadNonce a.cpu).base = (aeadNonce b.cpu).base
  text : (aeadText a.cpu a.text).base = (aeadText b.cpu b.text).base
  associated : (aeadAad a.cpu a.aad).base = (aeadAad b.cpu b.aad).base
  output : (aeadOutput a.cpu a.capacity).base = (aeadOutput b.cpu b.capacity).base
  textOffset : a.text.offset = b.text.offset
  aadOffset : a.aad.offset = b.aad.offset
  textCount : a.text.bytes.size = b.text.bytes.size
  aadCount : a.aad.bytes.size = b.aad.bytes.size
  capacity : a.capacity = b.capacity
  authenticates : release = true → mode = .openPacket → aeadGate mode a.text.bytes.size a.capacity = none →
    (expectedTag a (sealedCiphertext a.text.bytes) = sealedTag a.text.bytes ↔
      expectedTag b (sealedCiphertext b.text.bytes) = sealedTag b.text.bytes)

abbrev SameAeadPublic {base mode} (a b : AeadInvocation base mode) := AeadPublic a b true

abbrev SameAeadLayout {base mode} (a b : AeadInvocation base mode) := AeadPublic a b false

theorem AeadPublic.workspace {base mode a b release} (h : @AeadPublic base mode a b release) :
    aeadWorkspace a.cpu = aeadWorkspace b.cpu := by
  simp only [aeadWorkspace, reservedStack, h.stack]

theorem AeadPublic.count {base mode a b release} (h : @AeadPublic base mode a b release) :
    cipherCount a = cipherCount b := by
  cases mode <;> simp only [cipherCount, AeadMode.ciphertextSize, h.textCount]

theorem AeadPublic.source {base mode a b release} (h : @AeadPublic base mode a b release) :
    sourceAddr a = sourceAddr b := by
  simp only [sourceAddr, aeadPayload, h.text, h.textOffset]

theorem AeadPublic.target {base mode a b release} (h : @AeadPublic base mode a b release) :
    targetAddr a = targetAddr b := by
  simp only [targetAddr, h.output]

theorem AeadPublic.ciphertext {base mode a b release} (h : @AeadPublic base mode a b release) :
    ciphertextAddress a = ciphertextAddress b := by
  cases mode
  · exact h.target
  · exact h.source

theorem AeadPublic.gate {base mode a b release} (h : @AeadPublic base mode a b release) :
    aeadGate mode a.text.bytes.size a.capacity = aeadGate mode b.text.bytes.size b.capacity := by
  rw [h.textCount, h.capacity]

set_option maxRecDepth 8192 in
theorem SealGateTrace.public {base a b left right release} (h : @AeadPublic base .seal a b release)
    (l : SealGateTrace a left) (r : SealGateTrace b right) : left = right := by
  obtain ⟨startA, checkA, cmpA, eqA, enterA, gateA, lastA⟩ := l.parts
  obtain ⟨startB, checkB, cmpB, eqB, enterB, gateB, lastB⟩ := r.parts
  rw [h.stack] at enterA
  rw [h.text, h.output] at gateA
  have prologue := enterA.public enterB (by rfl)
  have initial := gateA.public gateB (by rfl) (fun _ => rfl)
  rw [h.capacity] at lastA
  have rest : cmpA = cmpB := by
    by_cases small : b.capacity < 40
    · rw [if_pos small] at lastA lastB
      exact lastA.trans lastB.symm
    · rw [if_neg small] at lastA lastB
      exact lastA.public lastB (by rfl) (fun _ => rfl)
  rw [eqA, eqB, prologue, initial, rest]

set_option maxRecDepth 8192 in
theorem OpenGateTrace.public {base a b left right release} (h : @AeadPublic base .openPacket a b release)
    (l : OpenGateTrace a left) (r : OpenGateTrace b right) : left = right := by
  obtain ⟨startA, tagA, nA, capA, cmpA, eqA, enterA, gateA, lastA⟩ := l.parts
  obtain ⟨startB, tagB, nB, capB, cmpB, eqB, enterB, gateB, lastB⟩ := r.parts
  rw [h.stack] at enterA
  rw [h.text] at gateA
  have prologue := enterA.public enterB (by rfl)
  have initial := gateA.public gateB (by rfl) (fun _ => rfl)
  rw [h.output, h.textCount, h.capacity] at lastA
  have rest : nA = nB ∧ capA = capB ∧ cmpA = cmpB := by
    by_cases short : b.text.bytes.size < 16
    · rw [if_pos short] at lastA lastB
      exact ⟨lastA.1.trans lastB.1.symm, lastA.2.1.trans lastB.2.1.symm, lastA.2.2.trans lastB.2.2.symm⟩
    · rw [if_neg short] at lastA lastB
      refine ⟨lastA.1.public lastB.1 (by rfl),
        lastA.2.1.public lastB.2.1 (by rfl) (fun _ => rfl), ?_⟩
      have backA := lastA.2.2
      have backB := lastB.2.2
      by_cases small : b.capacity < 24
      · rw [if_pos small] at backA backB
        exact backA.trans backB.symm
      · rw [if_neg small] at backA backB
        exact backA.public backB (by rfl) (fun _ => rfl)
  rw [eqA, eqB, prologue, initial, rest.1, rest.2.1, rest.2.2]

end Crypto.Poly1305.RISCV64
