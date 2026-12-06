import Proofs.AES128GCMAE.ARMOutputFrame
import Proofs.AES128CTR.ARM64CallReturn
import Proofs.AES128CTR.ARM64TraceFrames

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded InstructionObservation caller_region_contains_offset)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice stackRegion_slice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word read64_eq_of_cells savedRegister)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.AES128CTR.ARM64 (NativeReturn caller_restores decoded_register_frame ctrFrameLeaveEvents ctr_frame_leave_events)
open Crypto.Reference (gcmRequired)

structure SuccessfulReturn {base : Addr} (call : Invocation base) (body out : State) : Prop where
  abi : NativeReturn call.cpu out
  status : out.readReg64 .x0 = 0#64
  memory : out.mem = wroteHeader body

set_option maxRecDepth 12500 in
set_option maxHeartbeats 4000000 in
theorem successful_return {base : Addr} (call : Invocation base) {body s : State} {prior : List InstructionObservation}
    (history : LinkedExecution (imageAt base) call.cpu prior s)
    (hash : HashPrefix call body (authenticationValue call)) (written : OutputWritten call body s)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    let out := runDecoded (callerLeave locals) s
    ∃ obs, LinkedExecution (imageAt base) s obs out ∧ SuccessfulReturn call body out ∧ obs.length ≤ 8 ∧
      obs = ctrFrameLeaveEvents (base + 0x16c#64) (workspaceBase call.cpu) (call.cpu.readReg64 .lr) locals := by
  let out := runDecoded (callerLeave locals) s
  let saved := stackRegion call.cpu.sp 96
  have valid : saved.Valid := stackRegion_valid _ _ (by have := call.stackAvailable; omega)
  have savedToStack : saved = regionSlice (callStack call.cpu) 1440 96 := by
    rw [callStack, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have frameRead (i : Fin 12) : s.mem.canRead (atByte (savedFrame call.cpu) (8 * i.val)) 8 = true := by
    exact replay_keeps_read history _ 8 ((entry_access call).frameRead i)
  have words (i : Fin 12) : s.mem.read64 (atByte (savedFrame call.cpu) (8 * i.val)) = call.cpu.readReg64 (savedRegister i.val) := by
    have kept : s.mem.read64 (atByte (savedFrame call.cpu) (8 * i.val)) =
        (frameMem call.cpu 96#64).read64 (atByte (savedFrame call.cpu) (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      let p := atByte (atByte (savedFrame call.cpu) (8 * i.val)) j.val
      have bound : 8 * i.val + j.val < 96 := by have := i.isLt; have := j.isLt; omega
      have hit : saved.Contains p := by
        have point := caller_region_contains_offset saved valid (8 * i.val + j.val) bound
        simpa only [p, atByte, BitVec.ofNat_add, BitVec.add_assoc] using point
      have inStack : (callStack call.cpu).Contains p :=
        regionSlice_inside _ _ _ call.stackAccess.valid (by change 1440 + 96 ≤ 1536; decide) p (savedToStack ▸ hit)
      have offWork : ¬(workingStack call.cpu).Contains p := fun active => saved_disjoint_working call p ⟨active, hit⟩
      have offOutput : ¬(outputBuffer call.cpu call.outputExtent).Contains p := fun active => call.stackOutput p ⟨inStack, active⟩
      have offWritten : ¬(successWritten call).Contains p := fun active => offOutput (success_written_inside call room p active)
      have offCipher : ¬(ciphertextPayload call).Contains p := fun active => offOutput (ciphertext_payload_inside call room p active)
      exact (congrArg (fun m : Arm64.Memory => m.cells p) written.memory).trans
        ((writeback_frame call hash room p offWritten).trans (hash.frame p offWork offCipher))
    exact kept.trans (writeWords_word _ _ _ _ _ i.isLt (by decide))
  have stack : s.sp = Crypto.AES128CTR.ARM64.savedFrame call.cpu - locals.zeroExtend 64 := written.stack
  have active : s.status = call.cpu.status := written.running.trans call.live.symm
  obtain ⟨pc, sp, live, memory, regs⟩ := caller_restores call.cpu s locals (entry_access call).frameAligned frameRead words stack active
  obtain ⟨obs, core, ret⟩ := wrapper_fragment reject_path_bound.2.2 written.pc (call.images.kept history) (live.trans call.live)
  have status : out.readReg64 .x0 = 0#64 :=
    ((decoded_register_frame (fun r => r == 0) (callerLeave locals) s (by decide +kernel)).regs 0#5 (by decide)).trans written.status
  have restored : s.sp + locals.zeroExtend 64 = savedFrame call.cpu := by
    rw [stack, BitVec.sub_add_cancel]
    rfl
  have aligned : ((s.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true := by
    rw [restored, (entry_access call).frameAligned]
    rfl
  have savedReads (i : Fin 12) : s.mem.canRead (s.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [restored]
    exact frameRead i
  have savedLink : s.mem.read64 (s.sp + locals.zeroExtend 64 + 8#64) = call.cpu.readReg64 .lr := by
    rw [restored]
    exact words 1
  refine ⟨obs, ret, ⟨⟨pc, sp, live.trans call.live, regs⟩, status, memory.trans written.memory⟩, ?_, ?_⟩
  · rw [core.event_count]; decide +kernel
  · rw [core.decoded_events, ctr_frame_leave_events s locals _ aligned savedReads savedLink, written.pc, written.stack]

end Crypto.AES128GCMAE.ARM64
