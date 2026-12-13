import Proofs.Poly1305.ARM64AeadOutput

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Keccak256.ARM64 (destinations)
open Crypto.ChaCha20 (readBytes)
open Crypto.Reference (sealedTag sealedCiphertext)

theorem open_tag_checked : checkStraightLine openImage 0x104 verifyTag = true := by decide +kernel

theorem open_tag_offsets (s : Arm64.State) (n : Nat) (cpu : Arm64.State) (text : Crypto.Reference.ByteList)
    (pointer : s.readReg64 .x25 = ciphertextAddr cpu text .openPacket) (count : s.readReg64 .x24 = BitVec.ofNat 64 n) :
    s.readReg64 .x25 + s.readReg64 .x24 = cpu.readReg64 .x2 + BitVec.ofNat 64 (text.offset + n) := by
  rw [pointer, count, ciphertextAddr, aeadInputPayload, regionSlice, aeadTextRegion, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem verify_keeps (s : Arm64.State) (i : Fin 7) :
    (runDecoded verifyTag s).readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
    s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
  have check : ∀ j : Fin 7, verifyTag.all (fun ins =>
      (destinations ins).all fun r => decide (r ≠ .gpr (BitVec.ofNat 5 (19 + j.val)))) = true := by decide +kernel
  apply preserves_arguments
  · decide +kernel
  · intro op hit wrote
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (check i) op hit) _ wrote) rfl

theorem open_input_tag {base} (call : AeadInvocation base .openPacket) {s : Arm64.State}
    (enc : EncodedByteList s.mem (call.cpu.readReg64 .x2) call.text)
    (has : 16 ≤ call.text.bytes.size) :
    readBytes s.mem (call.cpu.readReg64 .x2 + BitVec.ofNat 64 (call.text.offset + cipherLength call)) 16 =
      sealedTag call.text.bytes := by
  apply Vector.ext
  intro i hi
  simp only [readBytes, Vector.getElem_ofFn, sealedTag]
  have inside : cipherLength call + i < call.text.bytes.size := by
    change call.text.bytes.size - 16 + i < call.text.bytes.size
    omega
  have lane := enc.bytes ⟨cipherLength call + i, inside⟩
  change s.mem.read8 (call.cpu.readReg64 .x2 + BitVec.ofNat 64 (call.text.offset + (cipherLength call + i))) =
    (call.text.bytes[cipherLength call + i]!).toBitVec at lane
  apply UInt8.toBitVec_inj.mp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  exact lane

structure OpenTagChecked {base} (call : AeadInvocation base .openPacket)
    (block : Arm64.Memory) (ciphertext : ByteArray) (out : Arm64.State) : Prop where
  pc : out.pc = LinkedRoutine.openPacket.address base +
    (if expectedTag call ciphertext = sealedTag call.text.bytes then 300#64 else 344#64)
  state : AeadAuthenticated base .openPacket call block ciphertext (authenticatedValue call block ciphertext) out
  status : out.readReg64 .x0 = 6#64

structure VerifyTagTrace {base} (call : AeadInvocation base .openPacket) (events : List InstructionObservation)
    (matchesTag : Bool) : Prop where
  trace : ∃ s,
    events = Crypto.HMACSHA256.ARM64.decodedEvents verifyTag s ∧
    s.pc = LinkedRoutine.openPacket.address base + 0x104#64 ∧ s.sp = aeadWorkspace call.cpu ∧
    s.readReg64 .x25 + s.readReg64 .x24 = call.cpu.readReg64 .x2 + BitVec.ofNat 64 (call.text.offset + cipherLength call) ∧
    s.mem.canRead (s.sp + 144#64) 8 = true ∧ s.mem.canRead (s.sp + 152#64) 8 = true ∧
    s.mem.canRead (s.readReg64 .x25 + s.readReg64 .x24) 8 = true ∧
    s.mem.canRead (s.readReg64 .x25 + s.readReg64 .x24 + 8#64) 8 = true ∧
    (runDecoded verifyTag s).pc = LinkedRoutine.openPacket.address base + (if matchesTag then 300#64 else 344#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem aead_verify_tag {base block ciphertext s first} (call : AeadInvocation base .openPacket)
    (prior : AeadReplay base call.cpu first s) (ready : AeadTagState call block ciphertext s)
    (accepts : gatesRead .openPacket call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay base call.cpu (first ++ events) out ∧ events.length = 10 ∧
      OpenTagChecked call block ciphertext out ∧ VerifyTagTrace call events (decide (expectedTag call ciphertext = sealedTag call.text.bytes)) := by
  have atTag : s.sp + 144#64 = aeadTagAddr call.cpu := congrArg (· + 144#64) ready.state.stack
  have stackLo : s.mem.canRead (s.sp + 144#64) 8 = true := by
    rw [atTag, aead_tag_address]
    exact prior.keeps_read _ _ (call.stack_canRead 352 8 (by decide))
  have stackHi : s.mem.canRead (s.sp + 152#64) 8 = true := by
    rw [ready.state.stack, aead_workspace, BitVec.add_assoc]
    exact prior.keeps_read _ _ (call.stack_canRead 360 8 (by decide))
  have hasTag := (aead_accepted accepts).1 rfl
  have available := call.text_count_fits
  have n : cipherLength call < 2 ^ 64 := by
    change call.text.bytes.size - 16 < 2 ^ 64
    omega
  have count : s.readReg64 .x24 = BitVec.ofNat 64 (cipherLength call) := by
    apply BitVec.eq_of_toNat_eq
    rw [ready.state.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt n]
  have tag := open_tag_offsets s (cipherLength call) call.cpu call.text ready.state.pointer count
  have read (i : Nat) (fit : i + 8 ≤ 16) :
      s.mem.canRead (s.readReg64 .x25 + s.readReg64 .x24 + BitVec.ofNat 64 i) 8 = true := by
    rw [tag, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc]
    let region := aeadBytesRegion (call.cpu.readReg64 .x2) call.text
    have valid := payload_extent call.text_extent call.textLayout
    apply prior.keeps_read
    exact caller_region_read _ region valid (call.inputRead region (by simp [region, aeadReadRegions]))
      (cipherLength call + i) (8 : Nat) (by change call.text.bytes.size - 16 + i + 8 ≤ call.text.bytes.size; omega)
  have tagLo : s.mem.canRead (s.readReg64 .x25 + s.readReg64 .x24) 8 = true := by simpa using read 0 (by decide)
  obtain ⟨pc, status, memory, stack, awake⟩ := verify_tag_effect s stackLo stackHi tagLo (read 8 (by decide))
  let out := runDecoded verifyTag s
  have encoding : EncodedByteList s.mem (call.cpu.readReg64 .x2) call.text :=
    call.textEncoding.preserved call.textLayout (Nat.le_refl _) call.text_extent
      (ready.state.inputs_kept accepts (aeadTextRegion call.cpu call.text) (by simp [aeadInputRegions]))
  have atCompare : s.pc = LinkedRoutine.openPacket.address base + 0x104#64 := ready.pc
  obtain ⟨events, run, replay⟩ := prior.fragment (r := .openPacket) open_tag_checked atCompare
    (call.code _ (by simp [aeadRoutines, aeadRoutine])) (awake.trans ready.state.live)
  have stopped : out.pc = LinkedRoutine.openPacket.address base +
      (if expectedTag call ciphertext = sealedTag call.text.bytes then 300#64 else 344#64) := by
    rw [pc, atCompare, atTag, tag, ready.tag, open_input_tag call encoding hasTag]
    split <;> rw [BitVec.add_assoc] <;> rfl
  have keeps := ready.state.advance accepts stack (awake.trans ready.state.live) (verify_keeps s)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) memory) (ready.state.accumulator.keep_memory memory)
  exact ⟨out, events, run, replay.event_count, ⟨stopped, keeps, status⟩,
    ⟨s, replay.decoded_events, atCompare, ready.state.stack, tag, stackLo, stackHi, tagLo, read 8 (by decide), by simpa only [decide_eq_true_eq] using stopped⟩⟩

end Crypto.Poly1305.ARM64
