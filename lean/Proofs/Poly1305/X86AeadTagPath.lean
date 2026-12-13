import Proofs.Poly1305.X86AeadStartMac
import Proofs.Poly1305.X86AeadTagIO

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline Crypto.Reference
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (byteView Event)
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.X86_64 (execute)
open EthLib.Cryptography.ChaCha20Poly1305 (Tag poly1305 poly1305Key macData)

def expectedTag {base mode} (call : AeadInvocation base mode) (ciphertext : ByteArray) : Tag :=
  poly1305 (poly1305Key call.key call.nonce) (macData call.aad.bytes ciphertext)

def tagPayload {base mode} (call : AeadInvocation base mode) : Word :=
  ciphertextAddress call + BitVec.ofNat 64 (cipherCount call)

def tagStartOffset : AeadMode → Nat
  | .seal => 0x152
  | .openPacket => 0x12b

structure TagReady {base mode} (call : AeadInvocation base mode) (ciphertext : ByteArray) (s : Cpu) : Prop where
  pc : s.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (tagStartOffset mode)
  inputs : AuthenticationInputs call ciphertext s
  tag : readBytes (byteView s.mem) (aeadTagAddress call.cpu) 16 = expectedTag call ciphertext
  encrypted : mode = .seal → chacha20Xor call.key 1 call.nonce call.text.bytes = .ok ciphertext
  opening : mode = .openPacket → ciphertext = sealedCiphertext call.text.bytes
  frame : ∀ p, 304 ≤ (p - (aeadStack call.cpu).base).toNat →
    (mode = .seal → cipherCount call ≤ (p - targetAddr call).toNat) →
    s.mem.read p = (pushedMemory call.cpu 6).read p

structure AeadTagTrace {base mode} (call : AeadInvocation base mode) (events : List Event) : Prop where
  parts : ∃ start middle args tail, events = middle ++ args ++ tail ∧ AuthStartTrace call start ∧
    AuthenticationTrace call start middle ∧
    FragmentTrace aeadEmitArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (emitArgsOffset mode)) [] args ∧
    LeafCallTrace emitImage base (emitLabel mode) .emit (aeadWorkspace call.cpu) (aeadStatePtr call.cpu)
      (aeadTagAddress call.cpu) tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12500000 in
theorem aead_make_tag {base mode} (call : AeadInvocation base mode)
    (ok : aeadGate mode call.text.bytes.size call.capacity = none) :
    ∃ out events ciphertext, AeadReplay mode base call.authority call.cpu events out ∧ TagReady call ciphertext out ∧ AeadTagTrace call events := by
  have capacity := accepted_has_room call ok
  obtain ⟨s, first, block, ciphertext, initial, ready, startTrace⟩ := aead_start_mac call ok
  obtain ⟨t, middle, absorb, inputs, pc, poly, frame, authTrace⟩ :=
    aead_authenticate_data call initial ready.ready ready.inputs capacity ready.state
  obtain ⟨out, args, tail, replay, _, returned, _, stack, tag, keep, held, argTrace, emitTrace⟩ :=
    aead_emit_tag call absorb block ciphertext ready.derived pc inputs.live inputs.stack poly
  have exterior (p : Word) (outside : 296 ≤ (p - (aeadStack call.cpu).base).toNat) :
      out.mem.read p = t.mem.read p := by
    apply keep
    · rw [tag_address_offset, copy_offset_distance _ _ 280 (by omega)]
      omega
    · rw [copy_offset_distance _ _ 128 (by omega)]
      omega
  have away (i : Nat) (hi : i < cipherCount call) :
      296 ≤ (ciphertextAddress call + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat := by
    apply Nat.le_trans (by decide : 296 ≤ 352)
    apply caller_outside_delta _ call.stackExtent
    intro h
    cases mode
    · exact call.stackOutput _ ⟨h, call.target_contains capacity i hi⟩
    · exact call.stackInputs _ (by simp [aeadInputs]) _ ⟨h, call.source_contains i hi⟩
  refine ⟨out, _, ciphertext, replay, ⟨?_, inputs.preserved stack returned.running held exterior away,
    tag, ready.encrypted, ready.opening, ?_⟩, ⟨first, middle, args, tail, rfl, startTrace, authTrace, argTrace, emitTrace⟩⟩
  · rw [returned.returns, resume, callPC, BitVec.add_assoc]
    cases mode <;> rfl
  · intro p outside disjoint
    exact (exterior p (by omega)).trans ((frame p (by omega)).trans (ready.frame p outside disjoint))

theorem tag_region_read {base mode} (call : AeadInvocation base mode) (off : Nat) (within : off + 8 ≤ 16) :
    DataPermitted call.authority (readWord (aeadTagAddress call.cpu + BitVec.ofNat 64 off)) := by
  apply word_read_permitted
  intro i hi
  rw [tag_address_offset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact call.stack_read (280 + (off + i)) (by omega)

theorem aead_output_write {base mode} (call : AeadInvocation base mode) (off : Nat)
    (within : off + 8 ≤ call.capacity) :
    DataPermitted call.authority (writeWord ((aeadOutput call.cpu call.capacity).base + BitVec.ofNat 64 off)) := by
  apply word_write_permitted
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact call.outputWrite _ (caller_region_contains_offset _ call.outputExtent (off + i) (by change off + i < call.capacity; omega))

theorem aead_input_tag {base s first} (call : AeadInvocation base .openPacket)
    (run : AeadReplay .openPacket base call.authority call.cpu first s) (has : 16 ≤ call.text.bytes.size) :
    readBytes (byteView s.mem) (tagPayload call) 16 = sealedTag call.text.bytes := by
  apply Vector.ext
  intro i hi
  simp only [readBytes, Vector.getElem_ofFn, sealedTag]
  have inside : cipherCount call + i < call.text.bytes.size := by
    change call.text.bytes.size - 16 + i < call.text.bytes.size
    omega
  have lane := (run.text_encoding call).bytes ⟨cipherCount call + i, inside⟩
  change (byteView s.mem).read8 ((aeadText call.cpu call.text).base + BitVec.ofNat 64 (call.text.offset + (cipherCount call + i))) =
    (call.text.bytes[cipherCount call + i]!).toBitVec at lane
  apply UInt8.toBitVec_inj.mp
  unfold tagPayload ciphertextAddress sourceAddr aeadPayload
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  exact lane

private theorem supplied_tag_read {base} (call : AeadInvocation base .openPacket)
    (has : 16 ≤ call.text.bytes.size) (off : Nat) (within : off + 8 ≤ 16) :
    DataPermitted call.authority (readWord (tagPayload call + BitVec.ofNat 64 off)) := by
  let r := aeadPayload (aeadText call.cpu call.text).base call.text
  have extent := call.extent (aeadText call.cpu call.text) (by simp [aeadInputs])
  obtain ⟨_, _, lo, hi⟩ := call.textLayout
  change (aeadText call.cpu call.text).base.toNat + call.text.size ≤ 2 ^ 64 at extent
  have fits : r.Valid := by
    change ((aeadText call.cpu call.text).base + BitVec.ofNat 64 call.text.offset).toNat + call.text.bytes.size ≤ 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : call.text.offset < 2 ^ 64)]
    have wraps := Nat.mod_le ((aeadText call.cpu call.text).base.toNat + call.text.offset) (2 ^ 64)
    omega
  apply word_read_permitted
  intro i hi
  change Readable call.authority (((r.base + BitVec.ofNat 64 (cipherCount call)) + BitVec.ofNat 64 off) + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  apply call.inputRead r (by simp [r, aeadReads, aeadText])
  apply caller_region_contains_offset _ fits
  change (call.text.bytes.size - 16) + (off + i) < call.text.bytes.size
  omega

structure VerifyTrace {base} (call : AeadInvocation base .openPacket) (events : List Event) : Prop where
  fragment : FragmentTrace verifyTag (routineAddress base .openPacket + 0x12b#64)
    [readWord (aeadWorkspace call.cpu + 160#64), readWord (aeadTagAddress call.cpu), readWord (tagPayload call),
     readWord (aeadTagAddress call.cpu + 8#64), readWord (tagPayload call + 8#64)] events
  branch : ∃ entry : Cpu, events = observations verifyTag entry ∧
    entry.rip = routineAddress base .openPacket + 0x12b#64 ∧
    (execute verifyTag entry).rip = routineAddress base .openPacket +
      (if expectedTag call (sealedCiphertext call.text.bytes) = sealedTag call.text.bytes then 0x157#64 else 0x1a2#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12500000 in
theorem aead_verify_tag {base s first ciphertext} (call : AeadInvocation base .openPacket)
    (prior : AeadReplay .openPacket base call.authority call.cpu first s) (ready : TagReady call ciphertext s)
    (ok : aeadGate .openPacket call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay .openPacket base call.authority call.cpu (first ++ events) out ∧
      out.rip = routineAddress base .openPacket +
        (if expectedTag call ciphertext = sealedTag call.text.bytes then 0x157#64 else 0x1a2#64) ∧
      out.ms = none ∧ out.regs.get .rax = 6#64 ∧ out.mem = s.mem ∧ AuthenticationInputs call ciphertext out ∧ VerifyTrace call events := by
  have destination : canonical (s.rip + 119#64) = true := by
    rw [ready.pc, BitVec.add_assoc]
    exact gate_destination call 0x1a2 (by decide +kernel)
  have localAddr : localTag s = aeadTagAddress call.cpu := by rw [localTag, ready.inputs.stack]; rfl
  have tagAddr : tagAddress s = tagPayload call := by
    change cipherSource .openPacket s + s.regs.get .r15 = _
    rw [ready.inputs.pointer, ready.inputs.registers.2.2.2.2.2]
    rfl
  have has := accepted_has_tag ok rfl
  have grants : DataGrants call.authority verifyTag s := by
    apply data_grants_of_events (verify_tag_accesses s ready.inputs.live)
    simp only [localAddr, tagAddr]
    intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · apply word_read_permitted
      intro i hi
      rw [ready.inputs.stack, aead_workspace, BitVec.add_assoc (aeadStack call.cpu).base 136#64 160#64]
      change Readable call.authority (((aeadStack call.cpu).base + 296#64) + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (296 + i) (by omega)
    · simpa only [BitVec.add_zero] using tag_region_read call 0 (by decide)
    · simpa only [BitVec.add_zero] using supplied_tag_read call has 0 (by decide)
    · exact tag_region_read call 8 (by decide)
    · exact supplied_tag_read call has 8 (by decide)
  obtain ⟨pc, live, mem, status, stack⟩ := verify_tag_effect s ready.inputs.live destination
  have checked : checkFragment decryptInstructions 0x12b verifyTag = true := by decide +kernel
  obtain ⟨events, replay, fragment⟩ := prior.fragment call checked ready.pc grants live
  let out := execute verifyTag s
  have branch : tagMismatch s = 0#64 ↔ expectedTag call ciphertext = sealedTag call.text.bytes := by
    rw [tag_mismatch_zero, localAddr, tagAddr, ready.tag, aead_input_tag call prior has]
  have outPC : out.rip = routineAddress base .openPacket +
      (if expectedTag call ciphertext = sealedTag call.text.bytes then 0x157#64 else 0x1a2#64) := by
    change (execute verifyTag s).rip = _
    simp only [pc, ready.pc, branch]
    split <;> rw [BitVec.add_assoc] <;> rfl
  have sameStack := stack.trans ready.inputs.stack
  have held := ready.inputs.registers.preserved (verify_tag_saved s ready.inputs.live destination)
  refine ⟨out, events, replay, outPC, live, status, mem,
    ⟨held, sameStack, live, ?_, ready.inputs.length, ?_⟩, ?_⟩
  · change out.mem.readSize .q (out.regs.get .rsp + 160#64) = _
    rw [show out.mem = s.mem from mem, show out.regs.get .rsp = s.regs.get .rsp from stack]
    exact ready.inputs.pointer
  · change messageAt (byteView out.mem) _ _ = _
    rw [show out.mem = s.mem from mem]
    exact ready.inputs.contents
  · refine ⟨?_, s, fragment.observations_eq, ready.pc, ?_⟩
    · apply FragmentTrace.of_replay fragment ready.pc live
      rw [verify_tag_accesses _ ready.inputs.live, ready.inputs.stack, localAddr, tagAddr]
    · exact (ready.opening rfl) ▸ outPC

end Crypto.Poly1305.X86_64
