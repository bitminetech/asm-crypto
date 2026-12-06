import Proofs.AES128GCMAD.ARMAuthGate
import Proofs.AES128CTR.ARM64CallReturn
import Proofs.AES128CTR.ARM64TraceFrames

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded InstructionObservation caller_region_contains_offset)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice stackRegion_slice regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word read64_eq_of_cells savedRegister)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.AES128CTR.ARM64 (NativeReturn caller_restores decoded_register_frame ctrFrameLeaveEvents ctr_frame_leave_events)
open Crypto.AES128GCMAE.ARM64 (Addr entryCapacity workspaceBase workingStack callStack)
open Crypto.Reference (gcmAD_wrongTag)

theorem saved_disjoint_working {base : Addr} (call : Invocation base) :
    (workingStack call.cpu).Disjoint (stackRegion call.cpu.sp 96) := by
  have saved : stackRegion call.cpu.sp 96 = regionSlice (callStack call.cpu) 1440 96 := by
    rw [callStack, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  rw [saved]
  exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by decide) (by change 1536 ≤ 1536; decide)

theorem saved_registers {base : Addr} (call : Invocation base) {s : State}
    (keeps : ∀ p, (stackRegion call.cpu.sp 96).Contains p → s.mem.cells p = (frameMem call.cpu 96#64).cells p)
    (i : Fin 12) :
    s.mem.read64 (atByte (savedFrame call.cpu) (8 * i.val)) = call.cpu.readReg64 (savedRegister i.val) := by
  let saved := stackRegion call.cpu.sp 96
  have valid : saved.Valid := stackRegion_valid _ _ (by have := call.stackAvailable; omega)
  have unchanged : s.mem.read64 (atByte (savedFrame call.cpu) (8 * i.val)) =
      (frameMem call.cpu 96#64).read64 (atByte (savedFrame call.cpu) (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    let p := atByte (atByte (savedFrame call.cpu) (8 * i.val)) j.val
    have bound : 8 * i.val + j.val < 96 := by have := i.isLt; have := j.isLt; omega
    have within : saved.Contains p := by
      have offset := caller_region_contains_offset saved valid (8 * i.val + j.val) bound
      simpa only [p, atByte, BitVec.ofNat_add, BitVec.add_assoc] using offset
    exact keeps p within
  exact unchanged.trans (writeWords_word _ _ _ _ _ i.isLt (by decide))

def leaveEvents {base : Addr} (call : Invocation base) : List InstructionObservation :=
  ctrFrameLeaveEvents (base + 0x188#64) (workspaceBase call.cpu) (call.cpu.readReg64 .lr) locals

set_option maxRecDepth 12500 in
set_option maxHeartbeats 4000000 in
theorem restore_at_leave {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (history : LinkedExecution (imageAt base) call.cpu prior s) (atLeave : s.pc = base + 0x188#64)
    (sp : s.sp = workspaceBase call.cpu) (live : s.status = .Running)
    (keeps : ∀ p, (stackRegion call.cpu.sp 96).Contains p → s.mem.cells p = (frameMem call.cpu 96#64).cells p) :
    let out := runDecoded (callerLeave locals) s
    ∃ events, LinkedExecution (imageAt base) s events out ∧ NativeReturn call.cpu out ∧
      out.mem = s.mem ∧ out.readReg64 .x0 = s.readReg64 .x0 ∧ events = leaveEvents call := by
  let out := runDecoded (callerLeave locals) s
  have atStack : s.sp = Crypto.AES128CTR.ARM64.savedFrame call.cpu - locals.zeroExtend 64 := sp
  have active : s.status = call.cpu.status := live.trans call.live.symm
  have frameRead (i : Fin 12) : s.mem.canRead (atByte (savedFrame call.cpu) (8 * i.val)) 8 = true :=
    replay_keeps_read history _ 8 ((entry_access call).frameRead i)
  have words := saved_registers call keeps
  obtain ⟨returned, finalSp, finalLive, memory, saved⟩ :=
    caller_restores call.cpu s locals (entry_access call).frameAligned frameRead words atStack active
  obtain ⟨events, replay, ret⟩ := wrapper_fragment guard_layout.2.2.2 atLeave (call.images.kept history) (finalLive.trans call.live)
  have result : out.readReg64 .x0 = s.readReg64 .x0 :=
    (decoded_register_frame (fun r => r == 0) (callerLeave locals) s (by decide +kernel)).regs 0#5 (by decide)
  have released : s.sp + locals.zeroExtend 64 = savedFrame call.cpu := by rw [atStack, BitVec.sub_add_cancel]; rfl
  have aligned : ((s.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true := by
    rw [released, (entry_access call).frameAligned]
    rfl
  have savedReads (i : Fin 12) : s.mem.canRead (s.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [released]
    exact frameRead i
  have savedLink : s.mem.read64 (s.sp + locals.zeroExtend 64 + 8#64) = call.cpu.readReg64 .lr := by
    rw [released]
    exact words 1
  refine ⟨events, ret, ⟨returned, finalSp, finalLive.trans call.live, saved⟩, memory, result, ?_⟩
  rw [replay.decoded_events, ctr_frame_leave_events s locals _ aligned savedReads savedLink, atLeave, sp]
  rfl

set_option maxRecDepth 12500 in
theorem wrong_tag_return {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (history : LinkedExecution (imageAt base) call.cpu prior s) (gate : AuthGate call s)
    (hasTag : 16 ≤ call.sealed.bytes.size) (room : 24 + (call.sealed.bytes.size - 16) ≤ (entryCapacity call.cpu).toNat)
    (wrong : ¬ tagAccepted call) :
    ∃ events out, LinkedExecution (imageAt base) s events out ∧ Result call out ∧ events = leaveEvents call := by
  have atLeave : s.pc = base + 0x188#64 := by simpa only [if_neg wrong] using gate.pc
  have keeps (p : Addr) (inside : (stackRegion call.cpu.sp 96).Contains p) :=
    gate.localFrame p (fun work => saved_disjoint_working call p ⟨work, inside⟩)
  obtain ⟨events, ret, abi, memory, status, observed⟩ := restore_at_leave call history atLeave gate.stack gate.running keeps
  have refResult : call.reference = (3, none) := gcmAD_wrongTag _ _ _ _ _ hasTag room wrong
  refine ⟨events, _, ret, ⟨abi, ?_, ?_, ?_⟩, observed⟩
  · rw [refResult]
    exact status.trans gate.status
  · intro value someOutput
    rw [refResult] at someOutput
    contradiction
  · intro p _ offStack _
    rw [memory, gate.localFrame p (fun hit => offStack (working_inside_stack call p hit))]
    exact frame_keeps_outside_stack call p offStack

end Crypto.AES128GCMAD.ARM64
