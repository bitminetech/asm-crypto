import Proofs.Secp256k1PointDouble.ARMField
import Proofs.Secp256k1PointDouble.ARMArguments

namespace Crypto.Secp256k1.PointDouble.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted call_state)
open Crypto.P256.PointLoad.ARM64 (FieldOp childOffset fieldValue fieldRead)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

def childBase (base : BitVec 64) (kind : FieldOp) : BitVec 64 :=
  base + BitVec.ofInt 64 (target kind) - childOffset kind

inductive Routine where
  | parent
  | field (kind : FieldOp)

def imageAt (base : BitVec 64) : Routine → Arm64.Program
  | .parent => codeImage base
  | .field kind => fieldImage (childBase base kind) kind

def argumentsRun (i : CallIndex) (s : State) : State :=
  runDecoded (arguments (operation i)) s

def entered (i : CallIndex) (s : State) : State :=
  runDecoded [jump i] (argumentsRun i s)

def performed (i : CallIndex) (s : State) : State :=
  fieldRun (operation i).kind (entered i s)

def fieldEvents (i : CallIndex) (s : State) :=
  (decodedEvents (arguments (operation i)) s ++ [instructionObservation (jump i) (argumentsRun i s)]) ++
    decodedEvents (fieldCode (operation i).kind) (entered i s)

theorem sites (i : CallIndex) :
    argumentOffset i + 16 = callOffset i ∧ callOffset i < 2 ^ 64 ∧
      BitVec.ofNat 64 (callOffset i) + BitVec.ofInt 64 (target (operation i).kind - (callOffset i : Int)) =
        BitVec.ofInt 64 (target (operation i).kind) := by
  have all : ∀ j : CallIndex, argumentOffset j + 16 = callOffset j ∧ callOffset j < 2 ^ 64 ∧
      BitVec.ofNat 64 (callOffset j) + BitVec.ofInt 64 (target (operation j).kind - (callOffset j : Int)) =
        BitVec.ofInt 64 (target (operation j).kind) := by decide +kernel
  exact all i

structure Returned (base : BitVec 64) (i : CallIndex) (s t : State) (words : Words) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (callOffset i + 4)
  memory : t.mem = writeLimbs s.mem (argumentAddress s (operation i).dst) words
  value : words.value =
    fieldValue (operation i).kind (readLimbs s.mem (s.readReg64 .x28)).value
      (readLimbs s.mem (argumentAddress s (operation i).left)).value
      (readLimbs s.mem (argumentAddress s (operation i).right)).value
  output : t.readReg64 .x19 = s.readReg64 .x19
  coefficientAddress : t.readReg64 .x27 = s.readReg64 .x27
  modulusAddress : t.readReg64 .x28 = s.readReg64 .x28
  stack : t.sp = s.sp
  status : t.status = .Running
  success : t.readReg64 .x0 = 0#64

/-- Execute the linked argument fragment and branch, then the checked field
    routine at its actual relocated entry. -/
theorem linked_field_call {base : BitVec 64} (i : CallIndex) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (live : s.status = .Running) (parent : (imageAt base .parent).CodeLoaded s.mem)
    (callee : (imageAt base (.field (operation i).kind)).CodeLoaded s.mem)
    (grants : fieldAccess (operation i).kind (entered i s))
    (left : (readLimbs s.mem (argumentAddress s (operation i).left)).value <
      (readLimbs s.mem (s.readReg64 .x28)).value)
    (right : (readLimbs s.mem (argumentAddress s (operation i).right)).value <
      (readLimbs s.mem (s.readReg64 .x28)).value) :
    ∃ words, LinkedExecution (imageAt base) s (fieldEvents i s) (performed i s) ∧
      Returned base i s (performed i s) words ∧ (fieldEvents i s).length ≤ 229 := by
  let args := argumentsRun i s
  let a := entered i s
  let kind := (operation i).kind
  have effect : Prepared (operation i) s args := prepare _ _
  have argsLive : args.status = .Running := effect.status.trans live
  have argsPc : args.pc = base + BitVec.ofNat 64 (callOffset i) := by
    rw [effect.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, (sites i).1]
  obtain ⟨events, replay⟩ := fragment_replay (call_checked i).1 pc parent argsLive
  have before := replay_linked (imageAt := imageAt base) (routine := Routine.parent) replay
    (checkStraightLine_permitted (call_checked i).1)
  have parentArgs : (codeImage base).CodeLoaded args.mem := by rw [effect.memory]; exact parent
  have relative : (args.pc - base).toNat = callOffset i := by
    rw [argsPc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sites i).2.1]
  have fetched : (codeImage base).fetch args.pc = some (jump i) := by
    change (((codeImage base).readWordOff (args.pc - base).toNat).bind Arm64.decode) = _
    rw [relative]
    exact (call_checked i).2
  let displacement := BitVec.ofInt 64 (target kind - (callOffset i : Int))
  have executed : a = (args.writeReg64 .lr (args.pc + 4#64)).setPC (args.pc + displacement) := by
    change Crypto.ChaCha20.ARM64.execute (.bl displacement) args = _
    exact call_state args displacement
  have aLive : a.status = .Running := by rw [executed]; exact argsLive
  have jumped : LinkedExecution (imageAt base) args [instructionObservation (jump i) args] a := by
    exact LinkedExecution.step (routine := Routine.parent) (.call displacement) argsLive fetched
      (loaded_fetch_of_fetch parentArgs fetched) (.nil _ aLive)
  have aMem : a.mem = s.mem := effect.memory
  have aEntry : a.pc = childBase base kind + childOffset kind := by
    change args.pc + displacement = _
    rw [argsPc, BitVec.add_assoc, (sites i).2.2]
    change base + BitVec.ofInt 64 (target kind) = _
    simp [childBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    bv_omega
  have aLink : a.readReg64 .lr = base + BitVec.ofNat 64 (callOffset i + 4) := by
    rw [executed]
    simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.Reg.lr,
      Arm64.RegFile.read, Arm64.RegFile.write, argsPc, BitVec.add_assoc, BitVec.ofNat_add]
  have keepsReg (reg : BitVec 5) (neq : reg ≠ 30#5) : a.readReg64 (.gpr reg) = args.readReg64 (.gpr reg) := by
    rw [executed]
    simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.Reg.lr,
      Arm64.RegFile.read, Arm64.RegFile.write, neq]
  have out : a.readReg64 .x3 = argumentAddress s (operation i).dst := (keepsReg 3 (by decide)).trans effect.output
  have lhs : a.readReg64 .x0 = argumentAddress s (operation i).left := (keepsReg 0 (by decide)).trans effect.left
  have rhs : a.readReg64 .x1 = argumentAddress s (operation i).right := (keepsReg 1 (by decide)).trans effect.right
  have modulus : a.readReg64 .x2 = s.readReg64 .x28 := (keepsReg 2 (by decide)).trans effect.modulus
  have leftValue : (fieldRead a .x0).value < (fieldRead a .x2).value := by
    simpa only [fieldRead, aMem, lhs, modulus] using left
  have rightValue : (fieldRead a .x1).value < (fieldRead a .x2).value := by
    simpa only [fieldRead, aMem, rhs, modulus] using right
  obtain ⟨words, result⟩ := field_effect kind a grants leftValue rightValue
  have active := result.live.trans aLive
  have calleeLoaded : (fieldImage (childBase base kind) kind).CodeLoaded a.mem := by
    rw [aMem]
    exact callee
  obtain ⟨childEvents, calleeReplay⟩ := field_replay aEntry calleeLoaded active
  have permitted : (fieldCode kind).all Crypto.Poly1305.ARM64.localInstruction = true := by
    generalize kind = k
    cases k <;> decide +kernel
  have after := replay_linked (imageAt := imageAt base) (routine := Routine.field kind) calleeReplay permitted
  have beforeExact : LinkedExecution (imageAt base) s
      (decodedEvents (arguments (operation i)) s) args := replay.decoded_events ▸ before
  have afterExact : LinkedExecution (imageAt base) a
      (decodedEvents (fieldCode kind) a) (performed i s) := calleeReplay.decoded_events ▸ after
  refine ⟨words, (beforeExact.append jumped).append afterExact,
    ⟨result.pc.trans aLink, ?_, ?_,
      (result.nonvolatile.regs 19 (by decide)).trans ((keepsReg 19 (by decide)).trans effect.parentOutput),
      (result.nonvolatile.regs 27 (by decide)).trans ((keepsReg 27 (by decide)).trans effect.parentCoefficient),
      (result.nonvolatile.regs 28 (by decide)).trans ((keepsReg 28 (by decide)).trans effect.parentModulus),
      result.stack.trans effect.stack, active, result.success⟩, ?_⟩
  · change (fieldRun kind a).mem = _
    rw [result.memory, out, aMem]
  · simpa only [fieldRead, aMem, lhs, rhs, modulus] using result.value
  · have startLength : events.length = 4 := by
      rw [replay.decoded_events, decodedEvents_length]
      rfl
    have childLength : childEvents.length ≤ 224 := by
      rw [calleeReplay.decoded_events, decodedEvents_length]
      generalize kind = leaf
      cases leaf <;> decide +kernel
    unfold fieldEvents
    rw [← replay.decoded_events, ← calleeReplay.decoded_events]
    simp only [List.length_append, List.length_singleton, startLength]
    omega

end Crypto.Secp256k1.PointDouble.ARM64
