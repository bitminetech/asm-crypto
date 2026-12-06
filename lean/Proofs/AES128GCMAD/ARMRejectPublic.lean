import Proofs.AES128GCMAD.ARMRejectTag

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_canRead)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave reserveLocals enter_caller)
open Crypto.AES128GCMAE.ARM64 (Addr entryCapacity entryCount workspaceBase)

theorem guard_exit_public {base : Addr} (call : Invocation base)
    (rejected : call.sealed.bytes.size < 16 ∨ (entryCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16)) :
    LinkedExecution (imageAt base) call.cpu (entryVisit call ++ leaveEvents call) (rejectedBeforeAuth call.cpu) ∧
      Result call (rejectedBeforeAuth call.cpu) := by
  let entry := call.cpu
  let captured := reserveLocals (enteredState entry 96#64) locals
  let guarded := prologueAndGuards entry
  let access := entry_access call
  have first := guard_replay_observed call
  have history := replay_linked (imageAt := imageAt base) (routine := .wrapper) first (guard_code_permitted entry)
  have entered : runDecoded (callerEnter locals) entry = captured :=
    enter_caller entry locals access.aligned access.frameAligned access.frameWrite
  have input : captured.mem.canRead (captured.readReg64 .x2 + 16#64) 8 = true :=
    writeWords_canRead _ _ _ _ _ _ access.inputRead
  have cap : captured.mem.canRead (captured.readReg64 .x4) 8 = true :=
    writeWords_canRead _ _ _ _ _ _ access.outputRead
  have body : guarded = preAuthGuard captured := by unfold guarded prologueAndGuards; rw [entered]
  obtain ⟨_, _, memory, stack, _⟩ := pre_auth_guard_effect captured input cap
  have finishedMem : guarded.mem = frameMem entry 96#64 := by rw [body, memory]; rfl
  have finishedSP : guarded.sp = workspaceBase entry := by rw [body, stack]; rfl
  have nativeReject : (entry.mem.read64 (entry.readReg64 .x2 + 16#64)).toNat < 16 ∨
      (entry.mem.read64 (entry.readReg64 .x4)).toNat < 24 + ((entry.mem.read64 (entry.readReg64 .x2 + 16#64)).toNat - 16) := by
    change (entryCount call.cpu).toNat < 16 ∨ (entryCapacity call.cpu).toNat < 24 + ((entryCount call.cpu).toNat - 16)
    rwa [input_count call]
  have pc : guarded.pc = base + 0x188#64 := (reject_before_auth entry access nativeReject).1.trans (congrArg (· + 0x188#64) call.pc)
  obtain ⟨events, ret, _, _, _, trace⟩ := restore_at_leave call history pc finishedSP first.done_running
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) finishedMem)
  obtain ⟨_, _, result, _⟩ := reject_before_auth_reference call rejected
  rw [trace] at ret
  exact ⟨history.append ret, result⟩

end Crypto.AES128GCMAD.ARM64
