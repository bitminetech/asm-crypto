import Proofs.AES128GCMAE.ARMHashTiming
import Proofs.AES128GHASH.ARM64.Reference

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.ChaCha20.ARM64 (execute)
open AES128GHASH (ethUpdate)
open AES128GHASH.ARM64 (bytesAt count limbsAt yRegion scratchRegion)

structure HashData (s : State) (message : ByteArray) : Prop where
  length : message.size = (count s).toNat
  reads : ∀ i (valid : i < message.size), s.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i) = message[i].toBitVec

private theorem message_of_data {base : Addr} (hash : Hash base) (message : ByteArray)
    (data : HashData hash.cpu message) : hash.message = message := by
  have length : hash.message.size = message.size := hash.message_size.trans data.length.symm
  apply ByteArray.ext
  apply Array.ext
  · exact length
  · intro i inside related
    change hash.message[i]'inside = message[i]'related
    rw [hash.message_byte]
    apply UInt8.toBitVec_inj.mp
    change (UInt8.ofBitVec (hash.cpu.mem.read8 (hash.cpu.readReg64 .x2 + BitVec.ofNat 64 i))).toBitVec = _
    rw [UInt8.toBitVec_ofBitVec]
    exact data.reads i related

structure HashReturned {base : Addr} (call : Invocation base) (before out : State) (message : ByteArray) : Prop where
  returns : out.pc = before.pc + 4#64
  stack : out.sp = workspaceBase call.cpu
  running : out.status = .Running
  value : (limbsAt out.mem (workspaceBase call.cpu + 768#64)).pack =
    ethUpdate (limbsAt before.mem (workspaceBase call.cpu + 768#64)).pack
      (limbsAt before.mem (workspaceBase call.cpu + 704#64)).pack message
  registers : ∀ i : Fin 31, 18 ≤ i.val → i.val ≠ 30 →
    out.readReg64 (.gpr (BitVec.ofNat 5 i.val)) = before.readReg64 (.gpr (BitVec.ofNat 5 i.val))
  frame : ∀ p, ¬(⟨workspaceBase call.cpu + 768#64, 16⟩ : Crypto.Baseline.Region).Contains p →
    ¬(Crypto.HMACSHA256.stackRegion (workspaceBase call.cpu) 16).Contains p →
    out.mem.cells p = before.mem.cells p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem update_hash {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu prior s) (window : HashWindow call s)
    (message : ByteArray) (data : HashData s message) :
    ∃ obs out, LinkedExecution (imageAt base) s obs out ∧
      obs.length ≤ 1 + AES128GHASH.ARM64.budget message.size ∧ HashReturned call s out message ∧
      ∃ site, HashTrace base site s obs out := by
  obtain ⟨site, hash, obs, out, cpu, atCall, stepped, returned, stack, live, budget, result, bodyObs, bodyTrace, replay⟩ := linked_hash call start window
  obtain ⟨_, _, mem, beforeStack, _⟩ := site.call.target_state atCall
  have sameMem : hash.cpu.mem = s.mem := (congrArg State.mem cpu).trans mem
  have sameStack : hash.cpu.sp = workspaceBase call.cpu := (congrArg State.sp cpu).trans (beforeStack.trans window.stack)
  have source : hash.cpu.readReg64 .x2 = s.readReg64 .x2 := by rw [cpu]; cases site <;> rfl
  have length : count hash.cpu = count s := by rw [cpu]; cases site <;> rfl
  have state : hash.cpu.readReg64 .x0 = workspaceBase call.cpu + 768#64 := by rw [cpu]; cases site <;> exact window.state
  have key : hash.cpu.readReg64 .x1 = workspaceBase call.cpu + 704#64 := by rw [cpu]; cases site <;> exact window.key
  have childData : HashData hash.cpu message := by
    refine ⟨?_, ?_⟩
    · rw [length]; exact data.length
    · intro i hi; rw [sameMem, source]; exact data.reads i hi
  have payload := message_of_data hash message childData
  have update := result.output
  unfold AES128GHASH.ARM64.SerialInvocation.reference yRegion AES128GHASH.ARM64.hRegion at update
  rw [payload, state, key, sameMem] at update
  refine ⟨obs, out, stepped, by simpa only [data.length] using budget,
    ⟨returned, stack, live, update, ?_, ?_⟩, ⟨site, atCall, bodyObs, bodyTrace, ?_⟩⟩
  · intro i over lr
    refine (result.abi.x18_to_x30 i over).trans ?_
    rw [cpu]
    have hard : (BitVec.ofNat 5 i.val) ≠ 30#5 := by
      intro equal
      apply lr
      have := congrArg BitVec.toNat equal
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)] at this
      exact this
    rw [CallSite.operation, Crypto.Poly1305.ARM64.call_state]
    simp [Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.Reg.lr,
      Arm64.RegFile.read, Arm64.RegFile.write, hard]
  · intro p offState offStack
    refine (result.frame p ?_ ?_).trans (congrArg (fun m : Arm64.Memory => m.cells p) sameMem)
    · unfold yRegion; rwa [state]
    · unfold scratchRegion
      rw [sameStack]
      exact offStack
  · rwa [length, cpu] at replay

end Crypto.AES128GCMAE.ARM64
