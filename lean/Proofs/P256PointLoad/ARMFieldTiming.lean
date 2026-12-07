import Proofs.P256PointLoad.ARMEngine
import Proofs.P256ModPow.ARMPublicFlow

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public needsFlags)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow checkedFlow operations)
open Crypto.Poly1305.ARM64 (Replay)

set_option maxRecDepth 17500
set_option maxHeartbeats 8500000

structure PublicAddresses (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  output : s.readReg64 .x19 = t.readReg64 .x19
  input : s.readReg64 .x20 = t.readReg64 .x20
  constants : s.readReg64 .x28 = t.readReg64 .x28

private def publicParent : List (BitVec 5) := [19, 20, 28]
private def publicChild : List (BitVec 5) := [0, 1, 2, 3, 30]

theorem PublicAddresses.arguments {s t : State} (same : PublicAddresses s t) (arg : FieldAddress) :
    argumentAt s arg = argumentAt t arg := by
  cases arg <;> simp only [argumentAt, same.pc, same.stack, same.output, same.constants]

private theorem parent_registers {s t : State} (same : PublicAddresses s t) : PublicRegisters publicParent s t := by
  refine ⟨same.pc, same.stack, ?_⟩
  intro r member
  simp only [publicParent, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with eq | eq | eq <;> subst r
  exacts [same.output, same.input, same.constants]

private theorem child_registers {base : BitVec 64} {s t : State} (same : PublicAddresses s t)
    (call : FieldCall) (selected : call ∈ fieldCalls) (site : s.pc = base + BitVec.ofNat 64 call.first) :
    PublicRegisters publicChild (fieldEntered call s) (fieldEntered call t) := by
  have a := field_entered_effect call s selected site
  have b := field_entered_effect call t selected (same.pc.symm.trans site)
  refine ⟨a.entry.trans b.entry.symm, a.stack.trans (same.stack.trans b.stack.symm), ?_⟩
  intro r h
  simp only [publicChild, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with eq | eq | eq | eq | eq <;> subst r
  · exact a.output.trans ((same.arguments _).trans b.output.symm)
  · exact a.lhs.trans ((same.arguments _).trans b.lhs.symm)
  · exact a.rhs.trans ((same.arguments _).trans b.rhs.symm)
  · exact a.pool.trans (same.constants.trans b.pool.symm)
  · exact a.link.trans b.link.symm

private theorem start_public {s t : State} (same : PublicAddresses s t) (call : FieldCall)
    (selected : call ∈ fieldCalls) (runningS : s.status = .Running) (runningT : t.status = .Running) :
    decodedEvents (fieldArgs call) s = decodedEvents (fieldArgs call) t := by
  let flow := fixedRegisters publicParent (fieldArgs call)
  have ops : operations flow = fieldArgs call := by
    rw [show flow = fixedRegisters publicParent (fieldArgs call) from rfl, operations, fixedRegisters, List.map_map]
    exact List.map_id _
  have flagFree : needsFlags (operations flow) = false := by
    simp only [fieldCalls, List.mem_cons, List.not_mem_nil, or_false] at selected
    rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have checked : checkedFlow publicParent flow = true := by
    simp only [fieldCalls, List.mem_cons, List.not_mem_nil, or_false] at selected
    rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have liveA : (runDecoded (operations flow) s).status = .Running := by
    rw [ops]
    exact (field_args_effect call s selected).status.trans runningS
  have liveB : (runDecoded (operations flow) t).status = .Running := by
    rw [ops]
    exact (field_args_effect call t selected).status.trans runningT
  have sameTrace := (paired_flow flow (parent_registers same)
    (fun impossible => (by rw [flagFree] at impossible; contradiction)) checked liveA liveB).1
  rwa [ops] at sameTrace

private theorem child_public {base : BitVec 64} {operation : FieldOp} {s t : State} {first second}
    (a : Replay (fieldImage base operation) s (fieldCode operation) first (fieldRun operation s))
    (b : Replay (fieldImage base operation) t (fieldCode operation) second (fieldRun operation t))
    (registers : PublicRegisters publicChild s t) : first = second := by
  cases operation with
  | mul => exact Crypto.P256.ModMul.ARM64.public_trace a b registers
  | add => exact Crypto.P256.ModAdd.ARM64.public_trace a b registers
  | sub => exact Crypto.P256.ModAdd.ARM64.paired_events a b registers Crypto.P256.ModSub.ARM64.verified_code.2.2

theorem field_events_public {base : BitVec 64} {s t : State} (same : PublicAddresses s t)
    (call : FieldCall) (selected : call ∈ fieldCalls) (site : s.pc = base + BitVec.ofNat 64 call.first)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (imageS : (fieldImage base call.operation).CodeLoaded s.mem) (imageT : (fieldImage base call.operation).CodeLoaded t.mem)
    (doneS : (fieldRun call.operation (fieldEntered call s)).status = .Running)
    (doneT : (fieldRun call.operation (fieldEntered call t)).status = .Running) : fieldEvents call s = fieldEvents call t := by
  have prepareS := field_args_effect call s selected
  have prepareT := field_args_effect call t selected
  have branch := call_observation_public call.delta
    (prepareS.pc.trans ((congrArg (fun pc => pc + 16#64) same.pc).trans prepareT.pc.symm))
    (prepareS.stack.trans (same.stack.trans prepareT.stack.symm))
  have left := field_entered_effect call s selected site
  have right := field_entered_effect call t selected (same.pc.symm.trans site)
  have loadedS : (fieldImage base call.operation).CodeLoaded (fieldEntered call s).mem := left.memory.symm ▸ imageS
  have loadedT : (fieldImage base call.operation).CodeLoaded (fieldEntered call t).mem := right.memory.symm ▸ imageT
  obtain ⟨_, proofS⟩ := field_replay left.entry loadedS doneS
  obtain ⟨_, proofT⟩ := field_replay right.entry loadedT doneT
  have arithmetic := child_public proofS proofT (child_registers same call selected site)
  rw [proofS.decoded_events, proofT.decoded_events] at arithmetic
  unfold fieldEvents enteredEvents fieldJump
  rw [start_public same call selected liveS liveT, branch, arithmetic]

end Crypto.P256.PointLoad.ARM64
