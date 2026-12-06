import Proofs.AES128GCMAD.ARMGuardPublic
import Proofs.AES128GCMAD.ARMGuardReady
import Proofs.AES128GCMAE.ARMCaller

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem read64_eq_of_cells writeWords_canRead writeWords_outside)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals)
open Crypto.AES128GCMAE.ARM64 (Addr entryCapacity entryCount workspaceBase)

structure ReadyState {base : Addr} (call : Invocation base) (out : State) : Prop where
  pc : out.pc = base + 0x5c#64
  running : out.status = .Running
  workspace : out.sp = workspaceBase call.cpu
  key : out.readReg64 .x19 = call.cpu.readReg64 .x0
  iv : out.readReg64 .x20 = call.cpu.readReg64 .x1
  sealed : out.readReg64 .x21 = call.cpu.readReg64 .x2
  aad : out.readReg64 .x22 = call.cpu.readReg64 .x3
  output : out.readReg64 .x23 = call.cpu.readReg64 .x4
  count : (out.readReg64 .x24).toNat = call.sealed.bytes.size - 16
  memory : out.mem = frameMem call.cpu 96#64

set_option maxRecDepth 9000 in
theorem ready_state {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (entryCapacity call.cpu).toNat) :
    ReadyState call (prologueAndGuards call.cpu) := by
  let s := call.cpu
  let frame := reserveLocals (enteredState s 96#64) locals
  have access := entry_access call
  have prologue : runDecoded (callerEnter locals) s = frame :=
    enter_caller s locals access.aligned access.frameAligned access.frameWrite
  have memory : frame.mem = frameMem s 96#64 := rfl
  have inputReg : frame.readReg64 .x2 = s.readReg64 .x2 := rfl
  have outputReg : frame.readReg64 .x4 = s.readReg64 .x4 := rfl
  have pc : frame.pc = base + 32#64 := by
    change call.cpu.pc + 28#64 + 4#64 = _
    rw [call.pc]
    simp [BitVec.add_assoc]
  have input : frame.mem.canRead (frame.readReg64 .x2 + 16#64) 8 = true := by
    rw [memory, inputReg]
    exact writeWords_canRead _ _ _ _ _ _ access.inputRead
  have output : frame.mem.canRead (frame.readReg64 .x4) 8 = true := by
    rw [memory, outputReg]
    exact writeWords_canRead _ _ _ _ _ _ access.outputRead
  have sealed : frame.mem.read64 (frame.readReg64 .x2 + 16#64) = entryCount s := by
    rw [memory, inputReg]
    exact read64_eq_of_cells _ fun i => writeWords_outside _ _ _ _ _ (access.inputOutsideFrame i)
  have capacity : frame.mem.read64 (frame.readReg64 .x4) = entryCapacity s := by
    rw [memory, outputReg]
    exact read64_eq_of_cells _ fun i => writeWords_outside _ _ _ _ _ (access.outputOutsideFrame i)
  have count : (entryCount s).toNat = call.sealed.bytes.size := input_count call
  have tagOnFrame : 16 ≤ (frame.mem.read64 (frame.readReg64 .x2 + 16#64)).toNat := by
    simpa only [sealed, count] using hasTag
  have roomOnFrame : 24 + ((frame.mem.read64 (frame.readReg64 .x2 + 16#64)).toNat - 16) ≤
      (frame.mem.read64 (frame.readReg64 .x4)).toNat := by
    simpa only [sealed, capacity, count] using room
  have ready := ready_for_auth frame input output tagOnFrame roomOnFrame
  unfold prologueAndGuards
  rw [show runDecoded (callerEnter locals) call.cpu = frame from prologue]
  refine ⟨?_, ready.status.trans call.live, ready.stack, ready.key, ready.iv, ready.sealed, ready.aad, ready.output,
    ?_, ready.memory.trans memory⟩
  · rw [ready.pc, pc]
    simp [BitVec.add_assoc]
  · rw [ready.count, sealed, BitVec.toNat_sub_of_le, count]
    · rfl
    · change 16 ≤ (entryCount s).toNat
      simpa only [count] using hasTag

theorem ready_caller {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (entryCapacity call.cpu).toNat) :
    ∃ events : List InstructionObservation,
      LinkedExecution (imageAt base) call.cpu events (prologueAndGuards call.cpu) ∧
      ReadyState call (prologueAndGuards call.cpu) ∧ events = entryVisit call := by
  have path := replay_linked (imageAt := imageAt base) (routine := .wrapper) (guard_replay_observed call) (guard_code_permitted call.cpu)
  exact ⟨entryVisit call, path, ready_state call hasTag room, rfl⟩

end Crypto.AES128GCMAD.ARM64
