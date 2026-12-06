import Proofs.AES128GCMAE.ARMCtrSetup
import Proofs.AES128CTR.ARM64WrapperSuccessRegions

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_outside savedRegister)
open Crypto.AES128CTR (blockInPlanes readCounter)
open Crypto.AES128CTR.ARM64 (CtrXorCallAccess CtrXorAccess ctrXorEntry ctrKeySlot planeFrom
  ctr_xor_entry_effect ctr_xor_access_of_regions ctr_xor_native_observed ctr_xor_registers
  ctr_xor_payload_ref ctrXorBudget ctr_xor_event_bound executeCtrXor xorModeArgument xor_outside_regions ctr_xor_cells
  ctrXorStackRegion ctrXorTargetRegion ctrXorEvents CtrCodeLoaded)
open Crypto.Reference (gcmCiphertext aes128Expand gcmJ0 gcmRequired)
open EthLib.Cryptography.Aes (inc roundKey)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private theorem ctr_keys_at_entry {base : Addr} (call : Invocation base) {s child : State}
    (placed : CtrPlacement call s child) (access : CtrXorCallAccess child) (round : Fin 11) :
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

structure CiphertextTrace {base : Addr} (entry : State) (events : List InstructionObservation) : Prop where
  access : CtrXorCallAccess entry
  image : CtrCodeLoaded (aesBase base) entry.mem
  visit : events = ctrXorEvents entry

structure CiphertextReady {base : Addr} (call : Invocation base) (before out : State) : Prop where
  pc : out.pc = base + 0xd0#64
  stack : out.sp = workspaceBase call.cpu
  running : out.status = .Running
  work : WorkRegisters call.cpu out
  cursor : out.readReg64 .x25 = (ciphertextPayload call).base
  frame : ∀ p, ¬(stackRegion (workspaceBase call.cpu) 544).Contains p → ¬(ciphertextPayload call).Contains p →
    out.mem.cells p = before.mem.cells p
  bytes : ∀ i (within : i < call.plaintext.bytes.size),
    out.mem.read8 (atByte (ciphertextPayload call).base i) =
      ((gcmCiphertext (aes128Expand call.key) call.iv call.plaintext.bytes)[i]'(
        by rwa [Crypto.Reference.gcmCiphertext_size])).toBitVec

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3400000 in
theorem ctr_encrypt_payload {base : Addr} (call : Invocation base) {s child : State} {events : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu events child) (placed : CtrPlacement call s child)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat)
    (keys : ∀ (round : Fin 11) (block : Fin 4),
      blockInPlanes (planeFrom child (workspaceBase call.cpu + BitVec.ofNat 64 (64 * round.val))) block =
        roundKey (Nr := 10) (aes128Expand call.key) round.val (by omega))
    (counter : (readCounter child.mem (child.readReg64 .x1)).block = inc 32 (gcmJ0 call.iv)) :
    ∃ observed out, LinkedExecution (imageAt base) child observed out ∧
      observed.length ≤ ctrXorBudget call.plaintext.bytes.size ∧ CiphertextReady call child out ∧
      CiphertextTrace (base := base) child observed := by
  let out := executeCtrXor child
  have images := call.images.kept start
  have regions := ctr_regions call start placed room
  have access := ctr_xor_access_of_regions _ child regions placed.pc placed.live images.aes images.literals
  let reference : CtrXorAccess child (aes128Expand call.key) := ⟨access, fun round block =>
    congrArg (fun planes => blockInPlanes planes block) (ctr_keys_at_entry call placed access round) |>.trans (keys round block)⟩
  have run := aes_path (base := base) (ctr_xor_native_observed _ child access placed.pc placed.live images.aes)
  have length : call.plaintext.bytes.size = (child.readReg64 .x4).toNat := placed.count.symm
  have input := input_encoding_kept call start
  have encoded (i : Nat) (bound : i < call.plaintext.bytes.size) :
      child.mem.read8 (atByte (child.readReg64 .x2) i) = call.plaintext.bytes[i].toBitVec := by
    rw [placed.source]
    simp only [inputPayload, regionSlice, inputBuffer, atByte, BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa only [getElem!_pos call.plaintext.bytes i bound] using input.bytes ⟨i, bound⟩
  obtain ⟨returned, stack, live, _, saved⟩ := ctr_xor_registers child (aes128Expand call.key) reference
  refine ⟨_, out, run, ?_, ⟨returned.trans placed.returns, stack.trans placed.stack, live.trans placed.live,
    placed.work.saved (fun i _ => saved i), (saved 8).trans placed.cursor, ?_, ?_⟩, ⟨access, images.aes, rfl⟩⟩
  · simpa only [placed.count] using ctr_xor_event_bound child access
  · intro p offStack offTarget
    have outsideStack : ¬(ctrXorStackRegion child).Contains p := by
      unfold ctrXorStackRegion
      rwa [placed.stack]
    have outsideTarget : ¬(ctrXorTargetRegion child).Contains p := by
      unfold ctrXorTargetRegion
      rw [placed.target, placed.count]
      exact offTarget
    have away := xor_outside_regions child p access regions outsideStack outsideTarget
    exact ctr_xor_cells _ _ reference p away.saved away.stack away.output
  · intro i hi
    have cipher := ctr_xor_payload_ref child (aes128Expand call.key) call.plaintext.bytes reference length encoded i hi
    simpa only [placed.target, counter, xorModeArgument, placed.mode, gcmCiphertext, BitVec.reduceEq,
      Bool.false_eq_true, if_false] using cipher

end Crypto.AES128GCMAE.ARM64
