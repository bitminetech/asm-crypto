import Proofs.AES128GCMAD.ARMBlockMemory
import Proofs.AES128CTR.ARM64EncryptEqual

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Poly1305.ARM64 (branchEvent)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase)
open Crypto.AES128CTR (blockInWords)
open Crypto.AES128CTR.ARM64 (CtrRoutine Encrypt4Regions encryptStackRegion encryptDataRegion encryptScheduleRegion
  encrypt_access_of_regions encrypt4_native_observed encrypt4_execution_effect encrypt4_block_ref encrypt4Schedule
  encrypt4Input planeFrom executeEncrypt4 encrypt4Budget encrypt4_event_bound encrypt4_serial_frame encrypt4Events
  EncryptFrameAccess EncryptBodyAccess encrypt4BodyEntry CtrCodeLoaded)
open Crypto.Reference (aes128Expand)
open EthLib.Cryptography.Aes (cipher)

def blockCaller (s : State) : State := execute CallSite.firstBlocks.operation s

structure BlockCipherTrace {base : Addr} (call : Invocation base) (before : State) (events : List InstructionObservation) : Prop where
  pc : (blockCaller before).pc = CtrRoutine.encrypt.address (aesBase base)
  stack : (blockCaller before).sp = workspaceBase call.cpu
  live : (blockCaller before).status = .Running
  schedule : (blockCaller before).readReg64 .x0 = workspaceBase call.cpu
  data : (blockCaller before).readReg64 .x1 = workspaceBase call.cpu + 704#64
  returns : (blockCaller before).readReg64 .lr = base + 0xb8#64
  frame : EncryptFrameAccess (blockCaller before)
  access : EncryptBodyAccess (encrypt4BodyEntry (blockCaller before))
  image : CtrCodeLoaded (aesBase base) (blockCaller before).mem
  visit : events = branchEvent (base + 0xb4#64) (workspaceBase call.cpu) (CtrRoutine.encrypt.address (aesBase base)) ::
    encrypt4Events (blockCaller before)

structure InitialCipher {base : Addr} (call : Invocation base) (before after : State) : Prop where
  pc : after.pc = base + 0xb8#64
  stack : after.sp = workspaceBase call.cpu
  running : after.status = .Running
  saved : ∀ i : Fin 12, i.val ≠ 1 → after.readReg64 (savedRegister i.val) = before.readReg64 (savedRegister i.val)
  frame : ∀ p, ¬(stackRegion (workspaceBase call.cpu) 384).Contains p →
    ¬(⟨workspaceBase call.cpu + 704#64, 64⟩ : Region).Contains p → after.mem.cells p = before.mem.cells p
  encrypted : ∀ i : Fin 4,
    blockInWords (planeFrom after (workspaceBase call.cpu + 704#64)) i =
      cipher 10 (aes128Expand call.key) (blockInWords (planeFrom before (workspaceBase call.cpu + 704#64)) i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem encrypt_first_blocks {base : Addr} (call : Invocation base) {entry s zeroed nonce counter ready : State}
    {prior : List InstructionObservation} (start : LinkedExecution (imageAt base) call.cpu prior ready)
    (schedule : ScheduleReady call entry s) (blocks : BlocksReady call s zeroed nonce counter ready) :
    ∃ obs out, LinkedExecution (imageAt base) ready obs out ∧ InitialCipher call ready out ∧ obs.length ≤ 1 + encrypt4Budget ∧
      BlockCipherTrace call ready obs := by
  let child := execute CallSite.firstBlocks.operation ready
  let out := executeEncrypt4 child
  have site : ready.pc = base + BitVec.ofNat 64 CallSite.firstBlocks.offset := blocks.pc
  have jump := CallSite.firstBlocks.native site (call.images.kept start) blocks.running
  have prefixRun := start.append jump
  obtain ⟨target, link, sameMem, sameSP, stillLive⟩ := CallSite.firstBlocks.target_state site
  have pc : child.pc = CtrRoutine.encrypt.address (aesBase base) := target.trans (linked_addresses base).2.1.symm
  have available : child.sp = workspaceBase call.cpu := sameSP.trans blocks.stack
  have live : child.status = .Running := stillLive.trans blocks.running
  have keyPtr : child.readReg64 .x0 = workspaceBase call.cpu := blocks.schedule
  have blocksPtr : child.readReg64 .x1 = workspaceBase call.cpu + 704#64 := blocks.blocks
  have childStack : encryptStackRegion child = stackRegion (workspaceBase call.cpu) 384 := by
    unfold encryptStackRegion
    rw [available]
  have payload : encryptDataRegion child = ⟨workspaceBase call.cpu + BitVec.ofNat 64 704, 64⟩ := by
    unfold encryptDataRegion encrypt4Input
    rw [blocksPtr]
  have keys : encryptScheduleRegion child = ⟨workspaceBase call.cpu + BitVec.ofNat 64 0, 704⟩ := by
    unfold encryptScheduleRegion
    rw [keyPtr, BitVec.add_zero]
  have scratch (p : Addr) (hit : (encryptStackRegion child).Contains p) :=
    child_inside call 384 (by decide) p (childStack ▸ hit)
  have blocksInside (p : Addr) (hit : (encryptDataRegion child).Contains p) :=
    slot_inside call 704 64 (by decide) p (payload ▸ hit)
  have keysInside (p : Addr) (hit : (encryptScheduleRegion child).Contains p) :=
    slot_inside call 0 704 (by decide) p (keys ▸ hit)
  have regions : Encrypt4Regions child := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [available]; have := workspace_room call; omega
    · rw [available]; exact workspace_aligned call
    · rw [payload]; exact slot_valid call 704 64 (by decide)
    · rw [keys]; exact slot_valid call 0 704 (by decide)
    · rw [childStack, payload]; exact child_slot_disjoint call 384 704 64 (by decide) (by decide)
    · rw [childStack, keys]; exact child_slot_disjoint call 384 0 704 (by decide) (by decide)
    · rw [keys, payload]
      intro p hit
      exact slot_disjoint call 0 704 704 64 (by decide) (by decide) p ⟨hit.2, hit.1⟩
    · intro p hit; exact read_of_run prefixRun (call.stackAccess.bytes p (scratch p hit))
    · intro p hit; exact write_of_run prefixRun (call.stackAccess.writes p (scratch p hit))
    · intro p hit; exact read_of_run prefixRun (call.stackAccess.bytes p (blocksInside p hit))
    · intro p hit; exact write_of_run prefixRun (call.stackAccess.writes p (blocksInside p hit))
    · intro p hit; exact read_of_run prefixRun (call.stackAccess.bytes p (keysInside p hit))
  have images := call.images.kept prefixRun
  obtain ⟨frame, body⟩ := encrypt_access_of_regions _ child regions pc live images.aes images.literals
  have native := aes_path (base := base) (encrypt4_native_observed _ child frame body pc live images.aes)
  obtain ⟨_, stack, status, returned, saved, _⟩ := encrypt4_execution_effect child frame body
  have next : out.pc = base + 0xb8#64 := by rw [returned, link, site, BitVec.add_assoc]; rfl
  have scheduleSame (round : Fin 11) : encrypt4Schedule child round = encrypt4Schedule ready round := rfl
  have returnAddress : child.readReg64 .lr = base + 0xb8#64 := by rw [link, site, BitVec.add_assoc]; rfl
  refine ⟨_, out, jump.append native, ⟨next, stack.trans available, status.trans live, ?_, ?_, ?_⟩, ?_,
    ⟨pc, available, live, keyPtr, blocksPtr, returnAddress, frame, body, images.aes, ?_⟩⟩
  · intro i savedByCaller
    refine (saved i).trans ?_
    fin_cases i <;> first | rfl | exact (savedByCaller rfl).elim
  · intro p offStack offBlocks
    have unchanged := encrypt4_serial_frame child regions frame body p (by rwa [childStack]) (by rwa [payload])
    exact unchanged.trans (congrArg (fun m : Arm64.Memory => m.cells p) sameMem)
  · intro i
    have result := encrypt4_block_ref child frame body (aes128Expand call.key) i
      (fun round => by rw [scheduleSame, initialized_schedule call schedule blocks]; exact schedule.roundKeys round i)
    rw [show encrypt4Input child = workspaceBase call.cpu + 704#64 from blocksPtr] at result
    exact result
  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    exact Nat.add_le_add_left (encrypt4_event_bound child) 1
  · change InstructionObservation.mk ready.pc child.pc ready.sp child.sp [] :: encrypt4Events child = _
    rw [blocks.pc, pc, blocks.stack, available]
    rfl

end Crypto.AES128GCMAD.ARM64
