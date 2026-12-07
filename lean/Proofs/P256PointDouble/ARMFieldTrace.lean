import Proofs.P256PointDouble.ARMExecute
import Proofs.P256PointLoad.ARMFieldTiming

namespace Crypto.P256.PointDouble.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded instructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow checkedFlow operations)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldImage fieldCode fieldRun field_replay childOffset)
open Crypto.Poly1305.ARM64 (Replay)

set_option maxRecDepth 21000
set_option maxHeartbeats 9500000

structure PublicFrame (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  output : s.readReg64 .x19 = t.readReg64 .x19
  coefficient : s.readReg64 .x27 = t.readReg64 .x27
  modulus : s.readReg64 .x28 = t.readReg64 .x28

theorem PublicFrame.argument {s t : State} (same : PublicFrame s t) (slot : Slot) :
    argumentAddress s slot = argumentAddress t slot := by
  simp only [argumentAddress, same.coefficient, same.stack]

private def parentRegs : List (BitVec 5) := [27, 28]
private def childRegs : List (BitVec 5) := [0, 1, 2, 3, 30]

private theorem parent_public {s t : State} (same : PublicFrame s t) :
    PublicRegisters parentRegs s t := by
  refine ⟨same.pc, same.stack, ?_⟩
  intro r h
  simp only [parentRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact same.coefficient
  · exact same.modulus

private theorem arguments_public {s t : State} (same : PublicFrame s t) (i : CallIndex)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    decodedEvents (arguments (operation i)) s = decodedEvents (arguments (operation i)) t := by
  let flow := fixedRegisters parentRegs (arguments (operation i))
  have ops : operations flow = arguments (operation i) := by
    rw [show flow = fixedRegisters parentRegs (arguments (operation i)) from rfl, operations, fixedRegisters, List.map_map]
    exact List.map_id _
  have options : ∀ j : CallIndex,
      checkedFlow parentRegs (fixedRegisters parentRegs (arguments (operation j))) = true ∧
      needsFlags (operations (fixedRegisters parentRegs (arguments (operation j)))) = false := by decide +kernel
  have checked : checkedFlow parentRegs flow = true := (options i).1
  have flagFree : needsFlags (operations flow) = false := (options i).2
  have afterS : (runDecoded (operations flow) s).status = .Running := by
    rw [ops]
    exact (prepare (operation i) s).status.trans liveS
  have afterT : (runDecoded (operations flow) t).status = .Running := by
    rw [ops]
    exact (prepare (operation i) t).status.trans liveT
  have trace := (paired_flow flow (parent_public same)
    (fun impossible => by rw [flagFree] at impossible; contradiction) checked afterS afterT).1
  rwa [ops] at trace

private theorem entered_location {base : BitVec 64} {s : State} (i : CallIndex)
    (pc : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    (entered i s).pc = childBase base (operation i).kind + childOffset (operation i).kind := by
  have prepared : Prepared (operation i) s (argumentsRun i s) := prepare _ _
  have argPC : (argumentsRun i s).pc = base + BitVec.ofNat 64 (callOffset i) := by
    rw [prepared.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, (sites i).1]
  change (argumentsRun i s).pc + BitVec.ofInt 64 (target (operation i).kind - (callOffset i : Int)) = _
  rw [argPC, BitVec.add_assoc, (sites i).2.2]
  simp [childBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  bv_omega

private theorem children_public {s t : State} (same : PublicFrame s t) (i : CallIndex) :
    PublicRegisters childRegs (entered i s) (entered i t) := by
  have sArgs := prepare (operation i) s
  have tArgs := prepare (operation i) t
  have branchPC : (argumentsRun i s).pc = (argumentsRun i t).pc :=
    sArgs.pc.trans ((congrArg (fun pc => pc + 16#64) same.pc).trans tArgs.pc.symm)
  obtain ⟨asOut, asLeft, asRight, asMod, _⟩ := branch_preserves_args i s
  obtain ⟨atOut, atLeft, atRight, atMod, _⟩ := branch_preserves_args i t
  refine ⟨?_, sArgs.stack.trans (same.stack.trans tArgs.stack.symm), ?_⟩
  · change (argumentsRun i s).pc + _ = (argumentsRun i t).pc + _
    rw [branchPC]
  · intro r member
    simp only [childRegs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact asOut.trans ((same.argument _).trans atOut.symm)
    · exact asLeft.trans ((same.argument _).trans atLeft.symm)
    · exact asRight.trans ((same.argument _).trans atRight.symm)
    · exact asMod.trans (same.modulus.trans atMod.symm)
    · change (argumentsRun i s).pc + 4#64 = (argumentsRun i t).pc + 4#64
      rw [branchPC]

private theorem primitive_public {base : BitVec 64} {kind : FieldOp} {s t : State} {a b}
    (first : Replay (fieldImage base kind) s (fieldCode kind) a (fieldRun kind s))
    (second : Replay (fieldImage base kind) t (fieldCode kind) b (fieldRun kind t))
    (same : PublicRegisters childRegs s t) : a = b := by
  cases kind with
  | mul => exact Crypto.P256.ModMul.ARM64.public_trace first second same
  | add => exact Crypto.P256.ModAdd.ARM64.public_trace first second same
  | sub => exact Crypto.P256.ModAdd.ARM64.paired_events first second same Crypto.P256.ModSub.ARM64.verified_code.2.2

theorem field_trace_public {base : BitVec 64} {s t : State} (same : PublicFrame s t) (i : CallIndex)
    (pc : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) (left : Resources base s) (right : Resources base t)
    (runS : (performed i s).status = .Running) (runT : (performed i t).status = .Running) :
    fieldEvents i s = fieldEvents i t := by
  let kind := (operation i).kind
  let delta := BitVec.ofInt 64 (target kind - (callOffset i : Int))
  have a := prepare (operation i) s
  have b := prepare (operation i) t
  have branch := call_observation_public delta
    (a.pc.trans ((congrArg (fun pc => pc + 16#64) same.pc).trans b.pc.symm))
    (a.stack.trans (same.stack.trans b.stack.symm))
  have sMem := (branch_preserves_args i s).2.2.2.2
  have tMem := (branch_preserves_args i t).2.2.2.2
  have loadedS : (fieldImage (childBase base kind) kind).CodeLoaded (entered i s).mem := by
    rw [sMem]; exact left.loaded (.field kind)
  have loadedT : (fieldImage (childBase base kind) kind).CodeLoaded (entered i t).mem := by
    rw [tMem]; exact right.loaded (.field kind)
  obtain ⟨_, pathS⟩ := field_replay (entered_location i pc) loadedS runS
  obtain ⟨_, pathT⟩ := field_replay (entered_location i (same.pc.symm.trans pc)) loadedT runT
  have leafTrace := primitive_public pathS pathT (children_public same i)
  rw [pathS.decoded_events, pathT.decoded_events] at leafTrace
  unfold fieldEvents
  rw [arguments_public same i left.active right.active, leafTrace]
  exact congrArg (fun event => (decodedEvents (arguments (operation i)) t ++ [event]) ++
    decodedEvents (fieldCode kind) (entered i t)) branch

end Crypto.P256.PointDouble.ARM64
