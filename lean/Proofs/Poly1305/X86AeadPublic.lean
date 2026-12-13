import Proofs.Poly1305.X86AeadTagPath

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline Crypto.Reference
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (saveSlots)

/-- Addresses and byte-list metadata are public. A valid opening discloses
the comparison result that determines whether plaintext is written. -/
structure AeadPublic {base mode} (a b : AeadInvocation base mode) (release : Bool) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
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
  simp only [aeadWorkspace, callerStack, h.stack]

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

theorem EntryTrace.public {base mode a b left right release} (h : @AeadPublic base mode a b release)
    (l : EntryTrace a left) (r : EntryTrace b right) : left = right := by
  change FragmentTrace _ _ (pushData saveSlots (a.cpu.regs.get .rsp)) _ at l
  rw [h.stack] at l
  exact l.public r (aead_entry_checked mode)

set_option maxRecDepth 8192 in
theorem SealGateTrace.public {base a b left right release} (h : @AeadPublic base .seal a b release)
    (l : SealGateTrace a left) (r : SealGateTrace b right) : left = right := by
  obtain ⟨entryA, capA, cmpA, eqA, prologueA, roomA, endA⟩ := l.parts
  obtain ⟨entryB, capB, cmpB, eqB, prologueB, roomB, endB⟩ := r.parts
  have txt : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx := h.text
  have dst : a.cpu.regs.get .r8 = b.cpu.regs.get .r8 := h.output
  rw [txt, dst] at roomA
  have ending : cmpA = cmpB := by
    rw [h.capacity] at endA
    by_cases small : b.capacity < 40
    · rw [if_pos small] at endA endB
      exact endA.trans endB.symm
    · rw [if_neg small] at endA endB
      exact endA.public endB gates_checked.2.1
  rw [eqA, eqB, prologueA.public h prologueB, roomA.public roomB gates_checked.1, ending]

set_option maxRecDepth 8192 in
theorem OpenGateTrace.public {base a b left right release} (h : @AeadPublic base .openPacket a b release)
    (l : OpenGateTrace a left) (r : OpenGateTrace b right) : left = right := by
  obtain ⟨entryA, countA, capA, cmpA, eqA, prologueA, sizeA, endA⟩ := l.parts
  obtain ⟨entryB, countB, capB, cmpB, eqB, prologueB, sizeB, endB⟩ := r.parts
  have txt : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx := h.text
  have dst : a.cpu.regs.get .r8 = b.cpu.regs.get .r8 := h.output
  rw [txt] at sizeA
  rw [h.textCount, h.capacity, dst] at endA
  have ending : capA = capB ∧ cmpA = cmpB := by
    by_cases short : b.text.bytes.size < 16
    · rw [if_pos short] at endA endB
      exact ⟨endA.1.trans endB.1.symm, endA.2.trans endB.2.symm⟩
    · rw [if_neg short] at endA endB
      refine ⟨endA.1.public endB.1 gates_checked.2.2.2.1, ?_⟩
      have lastA := endA.2
      have lastB := endB.2
      by_cases small : b.capacity < 24
      · rw [if_pos small] at lastA lastB
        exact lastA.trans lastB.symm
      · rw [if_neg small] at lastA lastB
        exact lastA.public lastB gates_checked.2.2.2.2
  rw [eqA, eqB, prologueA.public h prologueB, sizeA.public sizeB gates_checked.2.2.1, ending.1, ending.2]

end Crypto.Poly1305.X86_64
