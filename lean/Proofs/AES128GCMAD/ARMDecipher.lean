import Proofs.AES128GCMAD.ARMDecipherSetup
import Proofs.AES128CTR.ARM64WrapperSuccessRegions

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_outside)
open Crypto.AES128CTR (blockInPlanes readCounter readCounter_block)
open Crypto.AES128CTR.ARM64 (CtrXorCallAccess CtrXorAccess ctrXorEntry ctrKeySlot planeFrom
  ctr_xor_entry_effect ctr_xor_access_of_regions ctr_xor_native_observed ctr_xor_registers
  ctr_xor_payload_ref executeCtrXor xorModeArgument xor_outside_regions ctr_xor_cells
  ctrXorStackRegion ctrXorTargetRegion ctrXorEvents CtrCodeLoaded ctrXorBudget ctr_xor_event_bound)
open Crypto.AES128GCMAE.ARM64 (Addr entryCapacity workspaceBase workingStack callStack inputBuffer)
open Crypto.Reference (aes128Expand gcmCiphertext gcmEncryptedPayload gcmEncryptedPayload_size)

structure DecipherTrace {base : Addr} (entry : State) (events : List InstructionObservation) : Prop where
  access : CtrXorCallAccess entry
  image : CtrCodeLoaded (aesBase base) entry.mem
  visit : events = ctrXorEvents entry

structure Deciphered {base : Addr} (call : Invocation base) (out : State) : Prop where
  pc : out.pc = base + 0x178#64
  live : out.status = .Running
  stack : out.sp = workspaceBase call.cpu
  work : WorkArguments call out
  frame : ∀ p, ¬(workingStack call.cpu).Contains p → ¬(openedPayload call).Contains p →
    out.mem.cells p = (frameMem call.cpu 96#64).cells p
  bytes : ∀ i (within : i < payloadCount call),
    out.mem.read8 (atByte (openedPayload call).base i) =
      ((gcmCiphertext (aes128Expand call.key) call.iv (gcmEncryptedPayload call.sealed.bytes))[i]'(
        by rwa [Crypto.Reference.gcmCiphertext_size, gcmEncryptedPayload_size])).toBitVec

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private theorem decipher_keys_at_entry {base : Addr} (call : Invocation base) {s child : State}
    (placed : DecipherEntry call s child) (access : CtrXorCallAccess child) (round : Fin 11) :
    planeFrom (ctrXorEntry child) (ctrKeySlot (ctrXorEntry child) round) =
      planeFrom child (workspaceBase call.cpu + BitVec.ofNat 64 (64 * round.val)) := by
  obtain ⟨_, key, _, _, _, _, frame, _, _, _⟩ := ctr_xor_entry_effect child access.entry
  funext lane
  simp only [planeFrom, ctrKeySlot, key, placed.schedule]
  apply read64_eq_of_cells
  intro byte
  let offset := 64 * round.val + 8 * lane.val + byte.val
  let p := workspaceBase call.cpu + BitVec.ofNat 64 0 + BitVec.ofNat 64 offset
  have smaller : offset < 704 := by have := round.isLt; have := lane.isLt; have := byte.isLt; dsimp [offset]; omega
  have inSchedule : (⟨workspaceBase call.cpu + BitVec.ofNat 64 0, 704⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call 0 704 (by decide)) _ smaller
  have savedValid : (stackRegion child.sp 96).Valid :=
    stackRegion_valid _ _ (by rw [placed.stack]; have := workspace_room call; omega)
  have outside : 96 ≤ (p - (child.sp - 96#64)).toNat := caller_outside_delta _ savedValid p (fun hit =>
    child_slot_disjoint call 96 0 704 (by decide) (by decide) p ⟨placed.stack ▸ hit, inSchedule⟩)
  have untouched : (ctrXorEntry child).mem.cells p = child.mem.cells p := by
    rw [frame]
    exact writeWords_outside _ _ _ _ _ outside
  simpa only [p, offset, BitVec.ofNat_add, BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc] using untouched

set_option maxRecDepth 12500 in
set_option maxHeartbeats 4200000 in
theorem decipher_payload {base : Addr} (call : Invocation base) {s entry : State} {prior : List InstructionObservation}
    (history : LinkedExecution (imageAt base) call.cpu prior entry) (gate : AuthGate call s)
    (placed : DecipherEntry call s entry) (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) :
    ∃ observed out, LinkedExecution (imageAt base) entry observed out ∧ Deciphered call out ∧
      DecipherTrace (base := base) entry observed ∧ observed.length ≤ ctrXorBudget (payloadCount call) := by
  let out := executeCtrXor entry
  have images := call.images.kept history
  have regions := decipher_regions call history placed room
  have access := ctr_xor_access_of_regions _ entry regions placed.pc placed.live images.aes images.literals
  have material := gate.decipher.keep (t := entry) (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) placed.memory)
  let reference : CtrXorAccess entry (aes128Expand call.key) := ⟨access, fun round block =>
    (congrArg (fun planes => blockInPlanes planes block) (decipher_keys_at_entry call placed access round)).trans (material.keys round block)⟩
  have run := aes_path (base := base) (ctr_xor_native_observed _ entry access placed.pc placed.live images.aes)
  have length : (gcmEncryptedPayload call.sealed.bytes).size = (entry.readReg64 .x4).toNat :=
    (gcmEncryptedPayload_size _).trans placed.count.symm
  have input : Crypto.HMACSHA256.EncodedByteList entry.mem (inputBuffer call.cpu call.sealedExtent).base call.sealed := by
    apply call.sealedEncoding.preserved call.sealedLayout call.sealedSize call.sealedAccess.valid
    intro p inside
    have noStack : ¬(callStack call.cpu).Contains p := fun hit => call.separate p (.inl hit) (.inr (.inr (.inl inside)))
    rw [placed.memory]
    exact (gate.localFrame p (fun hit => noStack (working_inside_stack call p hit))).trans
      (frame_keeps_outside_stack call p noStack)
  have encoded (i : Nat) (bound : i < (gcmEncryptedPayload call.sealed.bytes).size) :
      entry.mem.read8 (atByte (entry.readReg64 .x2) i) = (gcmEncryptedPayload call.sealed.bytes)[i].toBitVec := by
    have size : i < call.sealed.bytes.size := by rw [gcmEncryptedPayload_size] at bound; omega
    rw [placed.source]
    simp only [ciphertextPayload, regionSlice, atByte, BitVec.add_assoc, ← BitVec.ofNat_add]
    have read := input.bytes ⟨i, size⟩
    change _ = ((call.sealed.bytes.extract 0 (payloadCount call))[i]'(by exact bound)).toBitVec
    simp only [ByteArray.getElem_extract, Nat.zero_add]
    simpa only [getElem!_pos call.sealed.bytes i size] using read
  obtain ⟨returned, stack, live, _, saved⟩ := ctr_xor_registers entry (aes128Expand call.key) reference
  refine ⟨_, out, run, ⟨returned.trans placed.returns, live.trans placed.live, stack.trans placed.stack,
    placed.work.saved (fun i _ => saved i), ?_, ?_⟩, ⟨access, images.aes, rfl⟩, ?_⟩
  · intro p outside offTarget
    have outsideStack : ¬(ctrXorStackRegion entry).Contains p := by
      unfold ctrXorStackRegion
      rw [placed.stack]
      exact fun hit => outside (working_child_inside call 544 (by decide) p hit)
    have outsideTarget : ¬(ctrXorTargetRegion entry).Contains p := by
      unfold ctrXorTargetRegion
      rw [placed.target, placed.count]
      exact offTarget
    have away := xor_outside_regions entry p access regions outsideStack outsideTarget
    exact (ctr_xor_cells _ _ reference p away.saved away.stack away.output).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) placed.memory).trans (gate.localFrame p outside))
  · intro i within
    have hi : i < (gcmEncryptedPayload call.sealed.bytes).size := by rwa [gcmEncryptedPayload_size]
    have counter : (readCounter entry.mem (entry.readReg64 .x1)).block = EthLib.Cryptography.Aes.inc 32 (Crypto.Reference.gcmJ0 call.iv) := by
      rw [readCounter_block, placed.counter]
      exact material.counter
    have bytes := ctr_xor_payload_ref entry (aes128Expand call.key) (gcmEncryptedPayload call.sealed.bytes) reference length encoded i hi
    simpa only [placed.target, counter, xorModeArgument, placed.mode, gcmCiphertext, BitVec.reduceEq, Bool.false_eq_true, if_false] using bytes
  · simpa only [placed.count] using ctr_xor_event_bound entry access

end Crypto.AES128GCMAD.ARM64
