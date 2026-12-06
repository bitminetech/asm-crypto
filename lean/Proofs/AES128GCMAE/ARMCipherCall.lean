import Proofs.AES128GCMAE.ARMInitialMemory
import Proofs.Poly1305.ARM64AeadTraceFragments
import Proofs.AES128CTR.ARM64EncryptEqual

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation caller_region_contains_offset)
open Crypto.Poly1305.ARM64 (branchEvent)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells)
open Crypto.AES128CTR (blockInPlanes blockInWords)
open Crypto.AES128CTR.ARM64 (CtrRoutine Encrypt4Regions encryptStackRegion encryptDataRegion encryptScheduleRegion
  encrypt_access_of_regions encrypt4_native_observed encrypt4_execution_effect encrypt4_block_ref encrypt4Schedule
  encrypt4Input subWordPlanes planeFrom executeEncrypt4 encrypt4Budget encrypt4_event_bound encrypt4_serial_frame
  EncryptFrameAccess EncryptBodyAccess encrypt4BodyEntry encrypt4Events CtrCodeLoaded)
open Crypto.Reference (aes128Expand)
open EthLib.Cryptography.Aes (cipher)

private theorem scale_round (round : Fin 11) : BitVec.ofNat 64 round.val <<< 6 = BitVec.ofNat 64 (64 * round.val) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2300000 in
theorem initialized_schedule {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    (schedule : ScheduleReady call entry s) (blocks : FirstBlocksReady call s zeroed nonce counter out)
    (round : Fin 11) :
    encrypt4Schedule out round = subWordPlanes s (workspaceBase call.cpu + (BitVec.ofNat 64 round.val <<< 6)) := by
  funext word
  unfold encrypt4Schedule planeFrom subWordPlanes
  rw [blocks.schedule, scale_round]
  apply read64_eq_of_cells
  intro byte
  let i := 64 * round.val + 8 * word.val + byte.val
  let p := workspaceBase call.cpu + BitVec.ofNat 64 0 + BitVec.ofNat 64 i
  have fits : i < 704 := by
    have := round.isLt
    have := word.isLt
    have := byte.isLt
    dsimp [i]
    omega
  have keyByte : (⟨workspaceBase call.cpu + BitVec.ofNat 64 0, 704⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call 0 704 (by decide)) _ fits
  have outside : ¬(initialWrites call.cpu).Contains p := fun hit =>
    slot_disjoint call 0 704 704 112 (by decide) (by decide) p ⟨keyByte, hit⟩
  have preserved := first_blocks_frame call schedule blocks p outside
  simpa only [p, i, BitVec.ofNat_add, BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc] using preserved

def blockCaller (s : State) : State := execute CallSite.firstBlocks.operation s

structure BlockCipherTrace {base : Addr} (call : Invocation base) (before : State) (events : List InstructionObservation) : Prop where
  pc : (blockCaller before).pc = CtrRoutine.encrypt.address (aesBase base)
  stack : (blockCaller before).sp = workspaceBase call.cpu
  live : (blockCaller before).status = .Running
  schedule : (blockCaller before).readReg64 .x0 = workspaceBase call.cpu
  data : (blockCaller before).readReg64 .x1 = workspaceBase call.cpu + 704#64
  returns : (blockCaller before).readReg64 .lr = base + 0xac#64
  frame : EncryptFrameAccess (blockCaller before)
  access : EncryptBodyAccess (encrypt4BodyEntry (blockCaller before))
  image : CtrCodeLoaded (aesBase base) (blockCaller before).mem
  visit : events = branchEvent (base + 0xa8#64) (workspaceBase call.cpu) (CtrRoutine.encrypt.address (aesBase base)) ::
    encrypt4Events (blockCaller before)

structure InitialCipher {base : Addr} (call : Invocation base) (before out : State) : Prop where
  pc : out.pc = base + 0xac#64
  stack : out.sp = workspaceBase call.cpu
  running : out.status = .Running
  saved : ∀ i : Fin 12, i.val ≠ 1 → out.readReg64 (savedRegister i.val) = before.readReg64 (savedRegister i.val)
  frame : ∀ p, ¬(stackRegion (workspaceBase call.cpu) 384).Contains p →
    ¬(⟨workspaceBase call.cpu + 704#64, 64⟩ : Region).Contains p → out.mem.cells p = before.mem.cells p
  encrypted : ∀ i : Fin 4,
    blockInWords (planeFrom out (workspaceBase call.cpu + 704#64)) i =
      cipher 10 (aes128Expand call.key) (blockInWords (planeFrom before (workspaceBase call.cpu + 704#64)) i)

set_option maxRecDepth 11500 in
set_option maxHeartbeats 2800000 in
theorem encrypt_first_blocks {base : Addr} (call : Invocation base) {entry s zeroed nonce counter ready : State}
    {events : List InstructionObservation} (start : LinkedExecution (imageAt base) call.cpu events ready)
    (schedule : ScheduleReady call entry s) (blocks : FirstBlocksReady call s zeroed nonce counter ready) :
    ∃ obs out, LinkedExecution (imageAt base) ready obs out ∧ obs.length ≤ 1 + encrypt4Budget ∧ InitialCipher call ready out ∧ BlockCipherTrace call ready obs := by
  let child := execute CallSite.firstBlocks.operation ready
  let out := executeEncrypt4 child
  have site : ready.pc = base + BitVec.ofNat 64 CallSite.firstBlocks.offset := blocks.pc
  have jump := CallSite.firstBlocks.native site (call.images.kept start) blocks.running
  have prefixRun := start.append jump
  obtain ⟨target, link, sameMem, sameSP, stillLive⟩ := CallSite.firstBlocks.target_state site
  have pc : child.pc = CtrRoutine.encrypt.address (aesBase base) := target.trans (addresses_match base).2.1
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
    · intro p hit; exact read_of_run call prefixRun (call.stackAccess.bytes p (scratch p hit))
    · intro p hit; exact write_of_run call prefixRun (call.stackAccess.writes p (scratch p hit))
    · intro p hit; exact read_of_run call prefixRun (call.stackAccess.bytes p (blocksInside p hit))
    · intro p hit; exact write_of_run call prefixRun (call.stackAccess.writes p (blocksInside p hit))
    · intro p hit; exact read_of_run call prefixRun (call.stackAccess.bytes p (keysInside p hit))
  have images := call.images.kept prefixRun
  obtain ⟨frame, body⟩ := encrypt_access_of_regions _ child regions pc live images.aes images.literals
  have native := aes_path (base := base) (encrypt4_native_observed _ child frame body pc live images.aes)
  obtain ⟨_, stack, status, returned, saved, _⟩ := encrypt4_execution_effect child frame body
  have next : out.pc = base + 0xac#64 := by rw [returned, link, site, BitVec.add_assoc]; rfl
  have scheduleSame (round : Fin 11) : encrypt4Schedule child round = encrypt4Schedule ready round := rfl
  refine ⟨_, out, jump.append native, ?_, ⟨next, stack.trans available, status.trans live, ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    exact Nat.add_le_add_left (encrypt4_event_bound child) 1
  · intro i savedByCaller
    refine (saved i).trans ?_
    fin_cases i <;> first | rfl | exact (savedByCaller rfl).elim
  · intro p offStack offBlocks
    have unchanged := encrypt4_serial_frame child regions frame body p
      (by rwa [childStack]) (by rwa [payload])
    exact unchanged.trans (congrArg (fun m : Arm64.Memory => m.cells p) sameMem)
  · intro i
    have result := encrypt4_block_ref child frame body (aes128Expand call.key) i
      (fun round => by rw [scheduleSame, initialized_schedule call schedule blocks]; exact schedule.roundKeys round i)
    rw [show encrypt4Input child = workspaceBase call.cpu + 704#64 from blocksPtr] at result
    exact result
  · have returns : child.readReg64 .lr = base + 0xac#64 := by rw [link, site, BitVec.add_assoc]; rfl
    refine ⟨pc, available, live, keyPtr, blocksPtr, returns, frame, body, images.aes, ?_⟩
    change instructionObservation CallSite.firstBlocks.operation ready :: encrypt4Events child = _
    change InstructionObservation.mk ready.pc child.pc ready.sp child.sp [] :: encrypt4Events child = _
    rw [blocks.pc, pc, blocks.stack, available]
    rfl

end Crypto.AES128GCMAE.ARM64
