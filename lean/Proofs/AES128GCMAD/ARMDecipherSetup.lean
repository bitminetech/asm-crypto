import Proofs.AES128GCMAD.ARMAuthGate
import Proofs.AES128CTR.ARM64CtrRegions

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (branchEvent stepEvents)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid stackRegion)
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrXorRegions ctrXorStackRegion ctrXorCounterRegion ctrXorKeyRegion
  ctrXorSourceRegion ctrXorTargetRegion decoded_register_frame)
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase entryCapacity inputBuffer outputBuffer)

abbrev payloadCount {base : Addr} (call : Invocation base) : Nat := call.sealed.bytes.size - 16

def openedPayload {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 24 (payloadCount call)

theorem ciphertext_fits {base : Addr} (call : Invocation base) : call.sealed.offset + payloadCount call ≤ call.sealedExtent := by
  have := call.sealedLayout.2.2.1
  have := call.sealedLayout.2.2.2
  have := call.sealedSize
  unfold payloadCount
  omega

theorem ciphertext_inside {base : Addr} (call : Invocation base) (p : Addr) (hit : (ciphertextPayload call).Contains p) :
    (inputBuffer call.cpu call.sealedExtent).Contains p :=
  regionSlice_inside _ _ _ call.sealedAccess.valid (ciphertext_fits call) p hit

theorem opened_inside {base : Addr} (call : Invocation base)
    (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) (p : Addr) (hit : (openedPayload call).Contains p) :
    (outputBuffer call.cpu call.outputExtent).Contains p :=
  regionSlice_inside _ _ _ call.outputAccess.valid (by simpa only [call.capacity] using room) p hit

def decipherVisit (base sp : Addr) : List InstructionObservation :=
  stepEvents (base + 0x15c#64) sp [[], [], [], [], [], []] ++
    [branchEvent (base + 0x174#64) sp (CtrRoutine.xor.address (aesBase base))]

private theorem decipher_setup_trace (s : State) : decodedEvents decipherArgs s = stepEvents s.pc s.sp [[], [], [], [], [], []] := by
  rfl

structure DecipherEntry {base : Addr} (call : Invocation base) (s entry : State) : Prop where
  live : entry.status = .Running
  pc : entry.pc = CtrRoutine.xor.address (aesBase base)
  stack : entry.sp = workspaceBase call.cpu
  returns : entry.readReg64 .lr = base + 0x178#64
  memory : entry.mem = s.mem
  work : WorkArguments call entry
  schedule : entry.readReg64 .x0 = workspaceBase call.cpu
  counter : entry.readReg64 .x1 = workspaceBase call.cpu + 800#64
  source : entry.readReg64 .x2 = (ciphertextPayload call).base
  target : entry.readReg64 .x3 = (openedPayload call).base
  count : (entry.readReg64 .x4).toNat = payloadCount call
  mode : entry.readReg64 .x5 = 1#64

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3500000 in
theorem place_decipher {base : Addr} (call : Invocation base) {s : State} {events : List InstructionObservation}
    (history : LinkedExecution (imageAt base) call.cpu events s) (gate : AuthGate call s) (matched : tagAccepted call) :
    ∃ observed child, LinkedExecution (imageAt base) s observed child ∧ DecipherEntry call s child ∧ observed = decipherVisit base (workspaceBase call.cpu) := by
  let ready := runDecoded decipherArgs s
  let child := execute CallSite.decipher.operation ready
  have pc : s.pc = base + 0x15c#64 := by simpa only [if_pos matched] using gate.pc
  obtain ⟨schedule, counter, source, target, count, mode, mem, stack, live, next⟩ := decipher_args_effect s
  have atChildCall : ready.pc = base + BitVec.ofNat 64 CallSite.decipher.offset := by rw [next, pc, BitVec.add_assoc]; rfl
  have active : ready.status = .Running := live.trans gate.running
  obtain ⟨observed, body, positioned⟩ := wrapper_fragment fragment_layout.2.2.2.2.2.2.2.2.2.1 pc (call.images.kept history) active
  have branch := CallSite.decipher.native atChildCall (call.images.kept (history.append positioned)) active
  obtain ⟨initial, link, childMem, childStack, childLive⟩ := CallSite.decipher.target_state atChildCall
  have returns : child.readReg64 .lr = base + 0x178#64 := by rw [link, atChildCall, BitVec.add_assoc]; rfl
  have work := gate.work.frame (decoded_register_frame _ decipherArgs s (by decide +kernel))
  have childWork : WorkArguments call child := ⟨work.key, work.iv, work.sealed, work.aad, work.output, work.count⟩
  have output : ready.readReg64 .x3 = (openedPayload call).base := by rw [target, gate.work.output]; rfl
  refine ⟨_, child, positioned.append branch, ⟨childLive.trans active, initial.trans (linked_addresses base).2.2.symm,
    childStack.trans (stack.trans gate.stack), returns, childMem.trans mem, childWork, schedule.trans gate.stack,
    counter.trans (congrArg (· + 800#64) gate.stack), source.trans gate.cursor, output, ?_, mode⟩, ?_⟩
  · change (ready.readReg64 .x4).toNat = _
    rw [count, gate.work.count]
  · have targetPC : child.pc = CtrRoutine.xor.address (aesBase base) := initial.trans (linked_addresses base).2.2.symm
    have jump : instructionObservation CallSite.decipher.operation ready =
        branchEvent (base + 0x174#64) (workspaceBase call.cpu) (CtrRoutine.xor.address (aesBase base)) := by
      change InstructionObservation.mk ready.pc child.pc ready.sp child.sp [] = _
      rw [atChildCall, targetPC, childStack, stack, gate.stack]
      rfl
    rw [body.decoded_events, decipher_setup_trace, pc, gate.stack, jump]
    rfl

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2100000 in
theorem decipher_regions {base : Addr} (call : Invocation base) {s child : State} {obs : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu obs child) (placed : DecipherEntry call s child)
    (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) : CtrXorRegions child := by
  have stack : ctrXorStackRegion child = stackRegion (workspaceBase call.cpu) 544 := by
    unfold ctrXorStackRegion
    rw [placed.stack]
  have counter : ctrXorCounterRegion child = ⟨workspaceBase call.cpu + BitVec.ofNat 64 800, 16⟩ := by
    unfold ctrXorCounterRegion
    rw [placed.counter]
  have keys : ctrXorKeyRegion child = ⟨workspaceBase call.cpu + BitVec.ofNat 64 0, 704⟩ := by
    unfold ctrXorKeyRegion
    rw [placed.schedule, BitVec.add_zero]
  have source : ctrXorSourceRegion child = ciphertextPayload call := by
    unfold ctrXorSourceRegion
    rw [placed.source, placed.count]
    rfl
  have target : ctrXorTargetRegion child = openedPayload call := by
    unfold ctrXorTargetRegion
    rw [placed.target, placed.count]
    rfl
  have stackInside p (hit : (ctrXorStackRegion child).Contains p) := child_inside call 544 (by decide) p (stack ▸ hit)
  have keyInside p (hit : (ctrXorKeyRegion child).Contains p) := slot_inside call 0 704 (by decide) p (keys ▸ hit)
  have counterInside p (hit : (ctrXorCounterRegion child).Contains p) := slot_inside call 800 16 (by decide) p (counter ▸ hit)
  have srcInside p (hit : (ctrXorSourceRegion child).Contains p) := ciphertext_inside call p (source ▸ hit)
  have dstInside p (hit : (ctrXorTargetRegion child).Contains p) := opened_inside call room p (target ▸ hit)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [placed.stack]; have := workspace_room call; omega
  · rw [placed.stack]; exact workspace_aligned call
  · rw [counter]; exact slot_valid call 800 16 (by decide)
  · rw [source]; exact regionSlice_valid _ _ _ call.sealedAccess.valid (ciphertext_fits call)
  · rw [target]; exact regionSlice_valid _ _ _ call.outputAccess.valid (by simpa only [call.capacity] using room)
  · rw [keys]; exact slot_valid call 0 704 (by decide)
  · rw [stack, counter]; exact child_slot_disjoint call 544 800 16 (by decide) (by decide)
  · intro p hit; exact call.separate p (.inl (stackInside p hit.1)) (.inr (.inr (.inl (srcInside p hit.2))))
  · intro p hit; exact call.stackOutput p ⟨stackInside p hit.1, dstInside p hit.2⟩
  · rw [stack, keys]; exact child_slot_disjoint call 544 0 704 (by decide) (by decide)
  · intro p hit; exact call.separate p (.inr (dstInside p hit.2)) (.inr (.inr (.inl (srcInside p hit.1))))
  · intro p hit; exact call.stackOutput p ⟨keyInside p hit.1, dstInside p hit.2⟩
  · intro p hit; exact read_of_run run (call.stackAccess.bytes p (stackInside p hit))
  · intro p hit; exact write_of_run run (call.stackAccess.writes p (stackInside p hit))
  · intro p hit; exact read_of_run run (call.stackAccess.bytes p (counterInside p hit))
  · intro p hit; exact read_of_run run (call.sealedAccess.bytes p (srcInside p hit))
  · intro p hit; exact write_of_run run (call.outputAccess.writes p (dstInside p hit))
  · intro p hit; exact read_of_run run (call.stackAccess.bytes p (keyInside p hit))

end Crypto.AES128GCMAD.ARM64
