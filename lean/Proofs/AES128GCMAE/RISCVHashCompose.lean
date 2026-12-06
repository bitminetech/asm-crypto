import Proofs.AES128GCMAE.RISCVHashData
import Proofs.AES128GCMAE.RISCVLengthsValue

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.ChaCha20 (atByte)
open Crypto.Reference (aes128Expand gcmJ0 gcmRequired gcmCiphertext_size gcmBlockValue gcmLengths)
open EthLib.Cryptography.Aes (cipher)
open AES128GHASH.RV64 (fullWords message runCall callCode)

structure HashState {base : Addr} (call : Invocation base) (s : CPU) (value : AES128GHASH.Block) : Prop where
  stack : s.reg 2#5 = wrapperStack call.cpu
  work : WorkRegisters call.cpu s
  payload : s.reg 23#5 = (ciphertextPayload call).base
  accum : (fullWords s.mem (workSlot call.cpu 768 16).base).pack = value
  key : (fullWords s.mem (workSlot call.cpu 704 16).base).pack = hashKey call
  mask : blockAt s.mem (wrapperStack call.cpu + 720#64) = cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)
  bytes : ∀ i : Fin call.plaintext.bytes.size,
    s.mem.read8 (atByte (ciphertextPayload call).base i.val) = (referenceCiphertext call)[i.val]!.toBitVec

theorem initial_hash_state {base : Addr} (call : Invocation base) {ctr s : CPU}
    (result : CiphertextResult call ctr s) (values : InitialValues call s) : HashState call s 0#128 := by
  refine ⟨result.stack, result.work, result.payload, ?_, ?_, values.mask, result.bytes⟩
  · rw [full_words_value, show (workSlot call.cpu 768 16).base = wrapperStack call.cpu + 768#64 from rfl, values.accum]
    simp only [gcmBlockValue, EthLib.Base.ByteOrder.ofBE_toBE, Nat.zero_mod]
  · rw [full_words_value, show (workSlot call.cpu 704 16).base = wrapperStack call.cpu + 704#64 from rfl, values.h]
    rfl

theorem HashState.move {base : Addr} {call : Invocation base} {s t : CPU} {value : AES128GHASH.Block}
    (old : HashState call s value) (stack : t.reg 2#5 = wrapperStack call.cpu) (work : WorkRegisters call.cpu t)
    (payload : t.reg 23#5 = (ciphertextPayload call).base) (memory : t.mem = s.mem) : HashState call t value := by
  refine ⟨stack, work, payload, ?_, ?_, ?_, ?_⟩ <;> rw [memory]
  exacts [old.accum, old.key, old.mask, old.bytes]

private theorem state_after_hash {base : Addr} (call : Invocation base) {s out : CPU} {src : Region} {resume : Nat}
    {value : AES128GHASH.Block} {data : ByteArray} (before : HashState call s value)
    (done : HashResult call src resume s out) (encoded : message s.mem src.base src.bytes = data)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    HashState call out (AES128GHASH.ethUpdate value (hashKey call) data) := by
  refine ⟨done.stack, done.work, done.payload, ?_, ?_, ?_, ?_⟩
  · rw [done.value, before.accum, before.key, encoded]
  · rw [full_words_value, show (workSlot call.cpu 704 16).base = wrapperStack call.cpu + 704#64 from rfl,
      done.keeps_block 704 (by decide), ← show (workSlot call.cpu 704 16).base = wrapperStack call.cpu + 704#64 from rfl,
      ← full_words_value]
    exact before.key
  · exact (done.keeps_block 720 (by decide)).trans before.mask
  · intro i
    have geom := ciphertext_payload_geometry call room
    have here : (ciphertextPayload call).Contains (atByte (ciphertextPayload call).base i.val) :=
      caller_region_contains_offset _ geom.1 _ i.isLt
    exact (read8_of_cell _ (done.keeps_output _ (geom.2 _ here))).trans (before.bytes i)

theorem ciphertext_message {base : Addr} (call : Invocation base) {s : CPU} {value : AES128GHASH.Block}
    (state : HashState call s value) :
    message s.mem (ciphertextPayload call).base (ciphertextPayload call).bytes = referenceCiphertext call := by
  have size : (referenceCiphertext call).size = call.plaintext.bytes.size := gcmCiphertext_size _ _ _
  apply message_equals _ _ _ _ size.symm
  intro i fit
  have valid : i < call.plaintext.bytes.size := by rwa [← size]
  have byte := state.bytes ⟨i, valid⟩
  rw [getElem!_pos (referenceCiphertext call) i fit] at byte
  exact byte

theorem hash_keeps_work_frame {base : Addr} {call : Invocation base} {s out : CPU} {src : Region} {resume : Nat}
    (done : HashResult call src resume s out) (p : Addr) (outside : ¬(workingRegion call.cpu).Contains p) :
    out.mem.cells p = s.mem.cells p :=
  done.frame p (outside_work call p outside 640 32 (by decide)) (outside_work_slot call p outside 768 16 (by decide))

structure HashPhase {base : Addr} (call : Invocation base) (src : Region) (resume : Nat) (s out : CPU)
    (setup events : List (List Access)) : Prop where
  child : ∃ entry, PlacedHash call src resume entry ∧ out = runCall entry ∧ events = setup ++ hashEvents entry
  frame : ∀ p, ¬(workingRegion call.cpu).Contains p → out.mem.cells p = s.mem.cells p

attribute [local irreducible] runDecoded runCall

set_option maxRecDepth 11000 in
theorem authenticate_aad {base : Addr} (call : Invocation base) {ctr s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (ciphertext : CiphertextResult call ctr s) (state : HashState call s 0#128)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ out events, NativePath call s events out ∧ out.pc = wrapperPC base 0xf6 ∧ HashState call out (aadValue call) ∧
      HashPhase call (aadPayload call) 0xf6 s out (observations associatedArgs s) events := by
  let entry := runDecoded associatedArgs s
  obtain ⟨args, ready⟩ := associated_entry call path ciphertext
  have fromRoot := path.add_wrapper args
  obtain ⟨replay, result⟩ := hash_run call fromRoot ready (associated_source call) (by decide)
  have memory : entry.mem = s.mem := (associated_args_effect s).mem
  have prepared := state.move ready.stack ready.work ready.payload memory
  have localRun : NativePath call s (observations associatedArgs s) entry := by
    have checked := NativePath.wrapper args (call.permissions.preserved path.keeps_permission) (.done entry)
    simpa only [List.append_nil] using checked
  refine ⟨runCall entry, _, localRun.append replay, result.returns,
    state_after_hash call prepared result (aad_message call fromRoot) room, ⟨⟨entry, ready, rfl, rfl⟩, ?_⟩⟩
  intro p outside
  exact (hash_keeps_work_frame result p outside).trans (congrArg (·.cells p) memory)

set_option maxRecDepth 11000 in
theorem authenticate_ciphertext {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (pc : s.pc = wrapperPC base 0xf6) (state : HashState call s (aadValue call))
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ out events, NativePath call s events out ∧ out.pc = wrapperPC base 0x102 ∧ HashState call out (ciphertextValue call) ∧
      HashPhase call (ciphertextPayload call) 0x102 s out (observations authenticationArgs s) events := by
  let entry := runDecoded authenticationArgs s
  obtain ⟨args, ready⟩ := authentication_entry call path pc state.stack state.work state.payload
  have fromRoot := path.add_wrapper args
  obtain ⟨replay, result⟩ := hash_run call fromRoot ready (ciphertext_source call room) (by decide)
  have memory : entry.mem = s.mem := (authentication_args_effect s).mem
  have prepared := state.move ready.stack ready.work ready.payload memory
  have localRun : NativePath call s (observations authenticationArgs s) entry := by
    have checked := NativePath.wrapper args (call.permissions.preserved path.keeps_permission) (.done entry)
    simpa only [List.append_nil] using checked
  refine ⟨runCall entry, _, localRun.append replay, result.returns,
    state_after_hash call prepared result (ciphertext_message call prepared) room, ⟨⟨entry, ready, rfl, rfl⟩, ?_⟩⟩
  intro p outside
  exact (hash_keeps_work_frame result p outside).trans (congrArg (·.cells p) memory)

def lengthPayload {base : Addr} (call : Invocation base) : ByteArray :=
  ⟨(gcmLengths call.associated.bytes.size call.plaintext.bytes.size).toArray⟩

theorem length_update {base : Addr} (call : Invocation base) :
    AES128GHASH.ethUpdate (ciphertextValue call) (hashKey call) (lengthPayload call) = authenticationValue call := by
  have size : (lengthPayload call).size = 16 := Vector.size_toArray _
  unfold AES128GHASH.ethUpdate
  rw [size]
  change AES128GHASH.mul (ciphertextValue call ^^^ AES128GHASH.ethPaddedBlock (lengthPayload call) 0) (hashKey call) = _
  rw [show AES128GHASH.ethPaddedBlock (lengthPayload call) 0 =
      gcmBlockValue (gcmLengths call.associated.bytes.size call.plaintext.bytes.size) from padded_block _]
  rfl

private theorem length_keeps_block {base : Addr} (call : Invocation base) {s : CPU} (sp : s.reg 2#5 = wrapperStack call.cpu)
    (off : Nat) (fits : off + 16 ≤ 784) :
    blockAt (lengthBody s).mem (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  apply block_at_congr
  intro i
  have inside := workspace_offset call off 16 i.val (by omega) i.isLt
  exact length_body_frame call sp _ (fun hit => workspace_disjoint call off 16 784 16 fits (by decide) _ ⟨inside, hit⟩)

private theorem length_hash_state {base : Addr} (call : Invocation base) {s : CPU} (state : HashState call s (ciphertextValue call))
    (placed : PlacedHash call (workSlot call.cpu 784 16) 0x1a0 (runDecoded lengthArgs (lengthBody s)))
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    HashState call (runDecoded lengthArgs (lengthBody s)) (ciphertextValue call) := by
  have memory := (length_args_effect (lengthBody s)).mem
  refine ⟨placed.stack, placed.work, placed.payload, ?_, ?_, ?_, ?_⟩
  · rw [memory, full_words_value, show (workSlot call.cpu 768 16).base = wrapperStack call.cpu + 768#64 from rfl,
      length_keeps_block call state.stack 768 (by decide)]
    exact (full_words_value _ _).symm.trans state.accum
  · rw [memory, full_words_value, show (workSlot call.cpu 704 16).base = wrapperStack call.cpu + 704#64 from rfl,
      length_keeps_block call state.stack 704 (by decide)]
    exact (full_words_value _ _).symm.trans state.key
  · rw [memory, length_keeps_block call state.stack 720 (by decide)]
    exact state.mask
  · intro i
    rw [memory]
    have region := ciphertext_payload_geometry call room
    have hit := caller_region_contains_offset _ region.1 i.val i.isLt
    have outside (h : (workSlot call.cpu 784 16).Contains (atByte (ciphertextPayload call).base i.val)) : False :=
      call.stackOutput _ ⟨(work_slot_geometry call 784 16 (by decide)).2 _ h, region.2 _ hit⟩
    exact (read8_of_cell _ (length_body_frame call state.stack _ outside)).trans (state.bytes i)

set_option maxRecDepth 11000 in
theorem authenticate_lengths {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (pc : s.pc = wrapperPC base 0x102) (state : HashState call s (ciphertextValue call))
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ out events, NativePath call s events out ∧ out.pc = wrapperPC base 0x1a0 ∧ HashState call out (authenticationValue call) ∧
      HashPhase call (workSlot call.cpu 784 16) 0x1a0 s out (lengthsEvents s) events := by
  let entry := runDecoded lengthArgs (lengthBody s)
  obtain ⟨args, ready⟩ := lengths_entry call path pc state.stack state.work state.payload
  have fromRoot := path.add_wrapper args
  obtain ⟨replay, result⟩ := hash_run call fromRoot ready (lengths_source call) (by decide)
  have memory : entry.mem = (lengthBody s).mem := (length_args_effect (lengthBody s)).mem
  have prepared := length_hash_state call state ready room
  have msg : message entry.mem (workSlot call.cpu 784 16).base (workSlot call.cpu 784 16).bytes = lengthPayload call := by
    rw [memory]
    change message (lengthBody s).mem (wrapperStack call.cpu + 784#64) 16 = _
    rw [block_message, length_words call path state.stack state.work]
    rfl
  have final := state_after_hash call prepared result msg room
  rw [length_update] at final
  have localRun : NativePath call s (lengthsEvents s) entry := by
    have checked := NativePath.wrapper args (call.permissions.preserved path.keeps_permission) (.done entry)
    simpa only [List.append_nil] using checked
  refine ⟨runCall entry, _, localRun.append replay, result.returns, final, ⟨⟨entry, ready, rfl, rfl⟩, ?_⟩⟩
  intro p outside
  exact (hash_keeps_work_frame result p outside).trans ((congrArg (·.cells p) memory).trans
    (length_body_frame call state.stack p (outside_work_slot call p outside 784 16 (by decide))))

end Crypto.AES128GCMAE.RISCV64
