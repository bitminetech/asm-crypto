import Proofs.AES128GCMAE.ARMCtrTiming
import Proofs.AES128GCMAE.ARMBlockCipherTiming
import Proofs.AES128GCMAE.ARMFirstMaterial

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells)
open Crypto.AES128CTR (readCounter_block blockInPlanes)
open Crypto.AES128CTR.ARM64 (planeFrom expandBudget encrypt4Budget ctrXorBudget)
open Crypto.Reference (gcmRequired aes128Expand gcmJ0)
open EthLib.Base.ByteOrder (toBE)
open EthLib.Cryptography.Aes (cipher)

structure CipherPrefix {base : Addr} (call : Invocation base) (ctrEntry out : State) : Prop where
  ciphertext : CiphertextReady call ctrEntry out
  frame : ∀ p, ¬(workingStack call.cpu).Contains p → ¬(ciphertextPayload call).Contains p →
    out.mem.cells p = (frameMem call.cpu 96#64).cells p
  accumulator : blockAt out.mem (workspaceBase call.cpu + 768#64) = toBE 16 0
  hashKey : blockAt out.mem (workspaceBase call.cpu + 704#64) = cipher 10 (aes128Expand call.key) (toBE 16 0)
  tagMask : blockAt out.mem (workspaceBase call.cpu + 720#64) = cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)

def entryEvents {base : Addr} (call : Invocation base) : List InstructionObservation :=
  capacityEvents base call.cpu.sp (call.cpu.readReg64 .x2) (call.cpu.readReg64 .x4)
    (entryCapacity call.cpu).toNat (entryCount call.cpu).toNat

def firstBlockEvents {base : Addr} (call : Invocation base) : List InstructionObservation :=
  initialBlockEvents base (workspaceBase call.cpu) (call.cpu.readReg64 .x1)

def ctrSetupEvents {base : Addr} (call : Invocation base) : List InstructionObservation :=
  ciphertextCallEvents base (workspaceBase call.cpu) (call.cpu.readReg64 .x2)

def cipherEvents {base : Addr} (call : Invocation base) (expand blocks ctr : List InstructionObservation) :=
  ((((entryEvents call ++ expand) ++ firstBlockEvents call) ++ blocks) ++ ctrSetupEvents call) ++ ctr

structure CipherPrefixTrace {base : Addr} (call : Invocation base) (entry : State) (events : List InstructionObservation) : Prop where
  phases : ∃ expanded initial placed expand blocks ctr,
    ExpansionTrace call expanded expand ∧ BlockCipherTrace call initial blocks ∧
    CtrPlacement call placed entry ∧ CiphertextTrace (base := base) entry ctr ∧ events = cipherEvents call expand blocks ctr

theorem CipherPrefixTrace.same_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} {xs ys : List InstructionObservation} (left : CipherPrefixTrace a s xs) (right : CipherPrefixTrace b t ys) : xs = ys := by
  obtain ⟨_, _, _, expA, blocksA, ctrA, expandA, blockA, placedA, xorA, actualA⟩ := left.phases
  obtain ⟨_, _, _, expB, blocksB, ctrB, expandB, blockB, placedB, xorB, actualB⟩ := right.phases
  have count := (input_count a).trans (same.inputCount.trans (input_count b).symm)
  rw [actualA, actualB, cipherEvents, cipherEvents, expansion_public same expandA expandB,
    block_cipher_public same blockA blockB, ciphertext_public_trace same placedA placedB xorA xorB]
  simp only [entryEvents, firstBlockEvents, ctrSetupEvents]
  rw [same.stack, same.capacity, count, workspace_public same, same.registers .x1 (by simp),
    same.registers .x2 (by simp), same.registers .x4 (by simp)]

private theorem ctr_preserves_block {base : Addr} (call : Invocation base) {pre child out : State}
    (placed : CtrPlacement call pre child) (encrypted : CiphertextReady call child out)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) (off : Nat) (fits : off + 16 ≤ 912) :
    blockAt out.mem (workspaceBase call.cpu + BitVec.ofNat 64 off) =
      blockAt pre.mem (workspaceBase call.cpu + BitVec.ofNat 64 off) := by
  apply Vector.ext
  intro i bound
  simp only [blockAt, Vector.getElem_ofFn]
  congr 1
  let p := workspaceBase call.cpu + BitVec.ofNat 64 off + BitVec.ofNat 64 i
  have inSlot : (⟨workspaceBase call.cpu + BitVec.ofNat 64 off, 16⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call off 16 fits) _ bound
  have noStack : ¬(Crypto.HMACSHA256.stackRegion (workspaceBase call.cpu) 544).Contains p :=
    fun hit => child_slot_disjoint call 544 off 16 (by decide) fits p ⟨hit, inSlot⟩
  have noTarget : ¬(ciphertextPayload call).Contains p := fun hit =>
    call.stackOutput p ⟨slot_inside call off 16 fits p inSlot, ciphertext_payload_inside call room p hit⟩
  exact read8_of_cell p ((encrypted.frame p noStack noTarget).trans
    (congrArg (fun m : Arm64.Memory => m.cells p) placed.memory))

set_option maxRecDepth 13000 in
set_option maxHeartbeats 5000000 in
theorem encrypt_prefix {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    ∃ observed entry out, LinkedExecution (imageAt base) call.cpu observed out ∧ CipherPrefix call entry out ∧
      observed.length ≤ 52 + expandBudget + encrypt4Budget + ctrXorBudget call.plaintext.bytes.size ∧
      CipherPrefixTrace call entry observed := by
  obtain ⟨startEvents, guarded, captured, guardedPC, guardedBound, startTrace⟩ := captured_entry call room
  obtain ⟨scheduleEvents, expanded, expandRun, schedule, scheduleBound, scheduleTrace⟩ := expand_from_captured call guarded captured guardedPC
  have throughSchedule := guarded.append expandRun
  obtain ⟨initEvents, initRun, blocks, initBound, initialTrace⟩ := initialize_blocks call throughSchedule captured schedule
  have throughBlocks := throughSchedule.append initRun
  have arguments := init_keeps_args (captured.work.saved schedule.saved)
  obtain ⟨firstEvents, initialCipher, initialRun, initialBound, initial, firstTrace⟩ := encrypt_first_blocks call throughBlocks schedule blocks
  have throughCipher := throughBlocks.append initialRun
  have material := first_cipher_material call throughSchedule schedule blocks initial
  obtain ⟨placementEvents, child, placementRun, placed, placementBound, setupTrace⟩ :=
    place_ciphertext call throughCipher initial.pc initial.stack initial.running (arguments.saved initial.saved)
  have entry := throughCipher.append placementRun
  have keys (round : Fin 11) (block : Fin 4) :
      blockInPlanes (planeFrom child (workspaceBase call.cpu + BitVec.ofNat 64 (64 * round.val))) block =
        EthLib.Cryptography.Aes.roundKey (Nr := 10) (aes128Expand call.key) round.val (by omega) := by
    have same : planeFrom child (workspaceBase call.cpu + BitVec.ofNat 64 (64 * round.val)) =
        planeFrom initialCipher (workspaceBase call.cpu + BitVec.ofNat 64 (64 * round.val)) := by
      funext word
      exact congrArg (fun m : Arm64.Memory => m.read64
        (workspaceBase call.cpu + BitVec.ofNat 64 (64 * round.val) + BitVec.ofNat 64 (8 * word.val))) placed.memory
    rw [same]
    exact material.roundKeys round block
  have counter := material.nextCounter
  have counterEq : (Crypto.AES128CTR.readCounter child.mem (child.readReg64 .x1)).block =
      EthLib.Cryptography.Aes.inc 32 (gcmJ0 call.iv) := by
    rw [readCounter_block, placed.counter, placed.memory]
    exact counter
  obtain ⟨xorEvents, out, xorRun, xorBound, bytes, xorTrace⟩ := ctr_encrypt_payload call entry placed room keys counterEq
  have hashKey := (ctr_preserves_block call placed bytes room 704 (by decide)).trans material.hashKey
  have tagMask := (ctr_preserves_block call placed bytes room 720 (by decide)).trans material.tagMask
  have zero := (ctr_preserves_block call placed bytes room 768 (by decide)).trans (first_cipher_accumulator call blocks initial)
  refine ⟨_, child, out, entry.append xorRun, ⟨bytes, ?_, zero, hashKey, tagMask⟩, ?_, ?_⟩
  · intro p outside offCiphertext
    have stack (depth : Nat) (within : depth ≤ 624) :
        ¬(Crypto.HMACSHA256.stackRegion (workspaceBase call.cpu) depth).Contains p :=
      fun hit => outside (working_child_inside call depth within p hit)
    have locals (off len : Nat) (within : off + len ≤ 816) :
        ¬(⟨workspaceBase call.cpu + BitVec.ofNat 64 off, len⟩ : Region).Contains p :=
      fun hit => outside (working_slot_inside call off len within p hit)
    have offSchedule : ¬(⟨workspaceBase call.cpu, 704⟩ : Region).Contains p := by
      have away := locals 0 704 (by decide)
      change ¬(⟨workspaceBase call.cpu + 0#64, 704⟩ : Region).Contains p at away
      rwa [BitVec.add_zero] at away
    exact (bytes.frame p (stack 544 (by decide)) offCiphertext).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) placed.memory).trans
      ((initial.frame p (stack 384 (by decide)) (locals 704 64 (by decide))).trans
      ((first_blocks_frame call schedule blocks p (locals 704 112 (by decide))).trans
      ((schedule.frame p (stack 624 (by decide)) offSchedule).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) captured.memory)))))
  · simp only [List.length_append]
    omega
  · refine ⟨_, _, _, scheduleEvents, firstEvents, xorEvents, scheduleTrace, firstTrace, placed, xorTrace, ?_⟩
    change ((((startEvents ++ scheduleEvents) ++ initEvents) ++ firstEvents) ++ placementEvents) ++ xorEvents = _
    rw [startTrace, initialTrace, setupTrace]
    rfl

end Crypto.AES128GCMAE.ARM64
