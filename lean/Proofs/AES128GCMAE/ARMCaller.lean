import Proofs.AES128GCMAE.ARMRejection
import Proofs.AES128GCMAE.ARMTrace
import Proofs.AES128GCMAE.ARMLinked

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem read64_eq_of_cells writeWords_canRead writeWords_outside)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals)
open Crypto.Reference (gcmRequired)

def workspaceBase (s : State) : Addr := savedFrame s - 816#64

structure Captured (s out : State) : Prop where
  key : out.readReg64 .x19 = s.readReg64 .x0
  iv : out.readReg64 .x20 = s.readReg64 .x1
  plaintext : out.readReg64 .x21 = s.readReg64 .x2
  associated : out.readReg64 .x22 = s.readReg64 .x3
  output : out.readReg64 .x23 = s.readReg64 .x4
  count : out.readReg64 .x24 = entryCount s
  stack : out.sp = workspaceBase s
  memory : out.mem = frameMem s 96#64
  active : out.status = s.status

private theorem entered_fields (s : State) (rights : RejectionAccess s) :
    let entered := reserveLocals (enteredState s 96#64) locals
    entered.mem.canRead (entered.readReg64 .x2 + 16#64) 8 = true ∧
      entered.mem.canRead (entered.readReg64 .x4) 8 = true ∧
      entryCount entered = entryCount s ∧ entryCapacity entered = entryCapacity s := by
  let entered := reserveLocals (enteredState s 96#64) locals
  have frame : entered.mem = frameMem s 96#64 := rfl
  have inArg : entered.readReg64 .x2 = s.readReg64 .x2 := rfl
  have outArg : entered.readReg64 .x4 = s.readReg64 .x4 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [frame, inArg]
    exact writeWords_canRead _ _ _ _ _ _ rights.inputRead
  · rw [frame, outArg]
    exact writeWords_canRead _ _ _ _ _ _ rights.outputRead
  · rw [entryCount, entryCount, frame, inArg]
    exact read64_eq_of_cells _ (fun i => writeWords_outside _ _ _ _ _ (rights.inputOutsideFrame i))
  · rw [entryCapacity, entryCapacity, frame, outArg]
    exact read64_eq_of_cells _ (fun i => writeWords_outside _ _ _ _ _ (rights.outputOutsideFrame i))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4300000 in
theorem captured_entry {base : Addr} (call : Invocation base) (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    ∃ events, LinkedExecution (imageAt base) call.cpu events (capacityBranch call.cpu) ∧
      Captured call.cpu (capacityBranch call.cpu) ∧ (capacityBranch call.cpu).pc = base + 0x50#64 ∧
      events.length ≤ 20 ∧
      events = capacityEvents base call.cpu.sp (call.cpu.readReg64 .x2) (call.cpu.readReg64 .x4)
        (entryCapacity call.cpu).toNat (entryCount call.cpu).toNat := by
  let s := call.cpu
  let entered := reserveLocals (enteredState s 96#64) locals
  let loaded := runDecoded entryArguments entered
  let out := capacityBranch s
  have rights := entry_access call
  have prologue : runDecoded (callerEnter locals) s = entered :=
    enter_caller s locals rights.aligned rights.frameAligned rights.frameWrite
  obtain ⟨readIn, readOut, sameIn, sameOut⟩ := entered_fields s rights
  have guard : out = runGuard loaded := by unfold out capacityBranch loaded; rw [prologue]
  obtain ⟨key, iv, input, associated, output, count, _, _, _, _, _, _⟩ := entry_arguments_effect entered readIn readOut
  have reg (r : Reg) (other : r ≠ .x9) : out.readReg64 r = loaded.readReg64 r :=
    (congrArg (fun s : State => s.readReg64 r) guard).trans (guard_preserves loaded r other)
  obtain ⟨branch, _, mem, stack, active⟩ := entry_capacity_effect entered readIn readOut
  have entersPC : entered.pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have enough : ¬(entryCapacity s).toNat < 40 + (entryCount s).toNat := by
    have count : (entryCount s).toNat = call.plaintext.bytes.size := input_count call
    have bound : gcmRequired call.plaintext ≤ (entryCapacity s).toNat := room
    rw [count]
    unfold gcmRequired at bound
    omega
  have atBody : out.pc = base + 0x50#64 := by
    rw [guard, branch, sameIn, sameOut, if_neg enough, entersPC]
    change call.cpu.pc + 32#64 + 48#64 = _
    rw [call.pc, BitVec.add_assoc]
    rfl
  obtain ⟨events, replay⟩ := capacity_replay base s rights call.pc call.live call.images.wrapper
  refine ⟨events, replay_linked (imageAt := imageAt base) (routine := .wrapper) replay (capacity_path_permitted _),
    ⟨(reg _ (by decide)).trans key, (reg _ (by decide)).trans iv, (reg _ (by decide)).trans input,
      (reg _ (by decide)).trans associated, (reg _ (by decide)).trans output, (reg _ (by decide)).trans (count.trans sameIn),
      (congrArg State.sp guard).trans stack, (congrArg State.mem guard).trans mem,
      (congrArg State.status guard).trans active⟩, atBody, ?_, ?_⟩
  · have bounded (under : Bool) : (capacityPath under).length ≤ 20 := by cases under <;> decide +kernel
    rw [replay.event_count]
    exact bounded _
  · rw [replay.decoded_events, (capacity_events s rights).1]
    change capacityEvents call.cpu.pc _ _ _ _ _ = _
    rw [call.pc]

end Crypto.AES128GCMAE.ARM64
