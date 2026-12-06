import Proofs.AES128GCMAE.ARMBufferGeometry
import Proofs.AES128GCMAE.ARMWorkRegisters
import Proofs.AES128GCMAE.ARMArguments
import Proofs.AES128CTR.ARM64CtrRegions

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (stepEvents nextEvent branchEvent)
open Crypto.HMACSHA256 (EncodedByteList regionSlice stackRegion)
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrXorRegions ctrXorStackRegion ctrXorCounterRegion ctrXorKeyRegion
  ctrXorSourceRegion ctrXorTargetRegion)
open Crypto.Reference (gcmRequired)

def ciphertextSetupEvents (pc stack src : Addr) : List InstructionObservation :=
  stepEvents pc stack [[], [], [], [⟨false, src + 8#64, 8⟩], [], [], [], []]

def ciphertextCallEvents (base stack src : Addr) : List InstructionObservation :=
  ciphertextSetupEvents (base + 0xac#64) stack src ++
    [branchEvent (base + 0xcc#64) stack (CtrRoutine.xor.address (aesBase base))]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2300000 in
private theorem ciphertext_setup_trace (s : State) (offset : s.mem.canRead (sourceHeader s) 8 = true) :
    decodedEvents setCiphertext s = ciphertextSetupEvents s.pc s.sp (s.readReg64 .x21) := by
  simp only [sourceHeader, Reg.x21] at offset
  simp (config := {decide := true}) [setCiphertext, addOffset, addRegisters, move, ciphertextSetupEvents,
    decodedEvents, stepEvents, nextEvent, instructionObservation, dataAccesses, execInstWithSvc,
    execAddSubImm, execLdr, evalAddSub, addWithCarry64_add, evalLogical, execMoveWide, State.readReg,
    State.writeReg, shiftVal, shift64, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    Memory.readSized, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x21, Reg.x23, Reg.x24, Reg.x25,
    offset, BitVec.add_assoc]

structure CtrPlacement {base : Addr} (call : Invocation base) (before entry : State) : Prop where
  live : entry.status = .Running
  pc : entry.pc = CtrRoutine.xor.address (aesBase base)
  stack : entry.sp = workspaceBase call.cpu
  returns : entry.readReg64 .lr = base + 0xd0#64
  memory : entry.mem = before.mem
  work : WorkRegisters call.cpu entry
  schedule : entry.readReg64 .x0 = workspaceBase call.cpu
  counter : entry.readReg64 .x1 = workspaceBase call.cpu + 800#64
  source : entry.readReg64 .x2 = (inputPayload call).base
  target : entry.readReg64 .x3 = (ciphertextPayload call).base
  count : (entry.readReg64 .x4).toNat = call.plaintext.bytes.size
  mode : entry.readReg64 .x5 = 1#64
  cursor : entry.readReg64 .x25 = (ciphertextPayload call).base

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6300000 in
theorem place_ciphertext {base : Addr} (call : Invocation base) {s : State} {events : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu events s) (atSetup : s.pc = base + 0xac#64)
    (sp : s.sp = workspaceBase call.cpu) (active : s.status = .Running) (args : WorkRegisters call.cpu s) :
    ∃ observed child, LinkedExecution (imageAt base) s observed child ∧ CtrPlacement call s child ∧
      observed.length ≤ 9 ∧ observed = ciphertextCallEvents base (workspaceBase call.cpu) (call.cpu.readReg64 .x2) := by
  let t := runDecoded setCiphertext s
  let child := execute CallSite.ciphertext.operation t
  have offsetRead : s.mem.canRead (sourceHeader s) 8 = true := by
    rw [sourceHeader, args.plaintext]
    exact source_word_read call start 8 (by decide)
  obtain ⟨schedule, counter, source, target, count, mode, cursor, stack, memory, status, pc⟩ :=
    ciphertext_arguments s offsetRead
  have tAt : t.pc = base + BitVec.ofNat 64 CallSite.ciphertext.offset := by
    rw [pc, atSetup, BitVec.add_assoc]
    rfl
  have tLive := status.trans active
  obtain ⟨obs, setupReplay, setup⟩ := wrapper_fragment fragment_layout.2.2.2.2.1 atSetup (call.images.kept start) tLive
  have jump := CallSite.ciphertext.native tAt (call.images.kept (start.append setup)) tLive
  obtain ⟨targetPC, link, sameMem, sameSP, stillLive⟩ := CallSite.ciphertext.target_state tAt
  have input := input_encoding_kept call start
  have sourceBase : t.readReg64 .x2 = (inputPayload call).base := by
    rw [source, sourceHeader, args.plaintext, input.offset]
    rfl
  have targetBase : ciphertextAddr s = (ciphertextPayload call).base := by
    rw [ciphertextAddr, args.output]
    rfl
  have next : child.readReg64 .lr = base + 0xd0#64 := by rw [link, tAt, BitVec.add_assoc]; rfl
  have tWork : WorkRegisters call.cpu t := ciphertext_keeps_args args
  have work : WorkRegisters call.cpu child :=
    ⟨tWork.key, tWork.iv, tWork.plaintext, tWork.associated, tWork.output, tWork.count⟩
  have scalarCount : (child.readReg64 .x4).toNat = call.plaintext.bytes.size := by
    change (t.readReg64 .x4).toNat = _
    rw [count, args.count]
    exact input_count call
  refine ⟨_, child, setup.append jump, ⟨stillLive.trans tLive, targetPC.trans (addresses_match base).2.2.1,
    sameSP.trans (stack.trans sp), next, sameMem.trans memory, work, schedule.trans sp,
    counter.trans (congrArg (· + 800#64) sp), sourceBase, target.trans targetBase, scalarCount,
    mode, cursor.trans targetBase⟩, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, setupReplay.event_count]
    decide +kernel
  · have branch : instructionObservation CallSite.ciphertext.operation t =
        branchEvent (base + 0xcc#64) (workspaceBase call.cpu) (CtrRoutine.xor.address (aesBase base)) := by
      change InstructionObservation.mk t.pc child.pc t.sp child.sp [] = _
      rw [tAt, targetPC, addresses_match base |>.2.2.1, sameSP, stack, sp]
      rfl
    rw [setupReplay.decoded_events, ciphertext_setup_trace s offsetRead, atSetup, sp, args.plaintext, branch]
    rfl

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2100000 in
theorem ctr_regions {base : Addr} (call : Invocation base) {s child : State} {obs : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu obs child) (placed : CtrPlacement call s child)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) : CtrXorRegions child := by
  have stack : ctrXorStackRegion child = stackRegion (workspaceBase call.cpu) 544 := by
    unfold ctrXorStackRegion
    rw [placed.stack]
  have counter : ctrXorCounterRegion child = ⟨workspaceBase call.cpu + BitVec.ofNat 64 800, 16⟩ := by
    unfold ctrXorCounterRegion
    rw [placed.counter]
  have keys : ctrXorKeyRegion child = ⟨workspaceBase call.cpu + BitVec.ofNat 64 0, 704⟩ := by
    unfold ctrXorKeyRegion
    rw [placed.schedule, BitVec.add_zero]
  have source : ctrXorSourceRegion child = inputPayload call := by
    unfold ctrXorSourceRegion
    rw [placed.source, placed.count]
    rfl
  have target : ctrXorTargetRegion child = ciphertextPayload call := by
    unfold ctrXorTargetRegion
    rw [placed.target, placed.count]
    rfl
  have stackInside p (hit : (ctrXorStackRegion child).Contains p) := child_inside call 544 (by decide) p (stack ▸ hit)
  have keyInside p (hit : (ctrXorKeyRegion child).Contains p) := slot_inside call 0 704 (by decide) p (keys ▸ hit)
  have counterInside p (hit : (ctrXorCounterRegion child).Contains p) := slot_inside call 800 16 (by decide) p (counter ▸ hit)
  have srcInside p (hit : (ctrXorSourceRegion child).Contains p) := input_payload_inside call p (source ▸ hit)
  have dstInside p (hit : (ctrXorTargetRegion child).Contains p) := ciphertext_payload_inside call room p (target ▸ hit)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [placed.stack]; have := workspace_room call; omega
  · rw [placed.stack]; exact workspace_aligned call
  · rw [counter]; exact slot_valid call 800 16 (by decide)
  · rw [source]; exact input_payload_valid call
  · rw [target]; exact ciphertext_payload_valid call room
  · rw [keys]; exact slot_valid call 0 704 (by decide)
  · rw [stack, counter]; exact child_slot_disjoint call 544 800 16 (by decide) (by decide)
  · intro p hit; exact call.separate p (.inl (stackInside p hit.1)) (.inr (.inr (.inl (srcInside p hit.2))))
  · intro p hit; exact call.stackOutput p ⟨stackInside p hit.1, dstInside p hit.2⟩
  · rw [stack, keys]; exact child_slot_disjoint call 544 0 704 (by decide) (by decide)
  · intro p hit; exact call.separate p (.inr (dstInside p hit.2)) (.inr (.inr (.inl (srcInside p hit.1))))
  · intro p hit; exact call.stackOutput p ⟨keyInside p hit.1, dstInside p hit.2⟩
  · intro p hit; exact read_of_run call run (call.stackAccess.bytes p (stackInside p hit))
  · intro p hit; exact write_of_run call run (call.stackAccess.writes p (stackInside p hit))
  · intro p hit; exact read_of_run call run (call.stackAccess.bytes p (counterInside p hit))
  · intro p hit; exact read_of_run call run (call.inputAccess.bytes p (srcInside p hit))
  · intro p hit; exact write_of_run call run (call.outputAccess.writes p (dstInside p hit))
  · intro p hit; exact read_of_run call run (call.stackAccess.bytes p (keyInside p hit))

end Crypto.AES128GCMAE.ARM64
