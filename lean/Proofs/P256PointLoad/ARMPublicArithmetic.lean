import Proofs.P256PointLoad.ARMArithmeticState
import Proofs.P256PointLoad.ARMPublicInput

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (PublicFlow operations checkedFlow fixedRegisters paired_flow)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 14500
set_option maxHeartbeats 7500000

theorem paired_field_call {base : BitVec 64} {one two : Invocation base} (publicInputs : SamePublic one two)
    {s t : State} {known : SlotValues} (left : ArithmeticState one s known) (right : ArithmeticState two t known)
    (i : Fin 9) (pcLeft : s.pc = base + BitVec.ofNat 64 (nativeCall i).first)
    (pcRight : t.pc = base + BitVec.ofNat 64 (nativeCall i).first) {a b : Nat}
    (valueA : valueOf known (plan i).lhs = some a) (valueB : valueOf known (plan i).rhs = some b) :
    ∃ afterLeft afterRight, LinkedExecution (imageAt base) s (fieldEvents (nativeCall i) s) afterLeft ∧
      LinkedExecution (imageAt base) t (fieldEvents (nativeCall i) s) afterRight ∧
      afterLeft.pc = base + BitVec.ofNat 64 ((nativeCall i).first + 20) ∧
      afterRight.pc = base + BitVec.ofNat 64 ((nativeCall i).first + 20) ∧
      ArithmeticState one afterLeft (setSlot known (plan i).target (fieldValue (plan i).operation prime a b)) ∧
      ArithmeticState two afterRight (setSlot known (plan i).target (fieldValue (plan i).operation prime a b)) := by
  obtain ⟨leftOut, replayLeft, nextLeft, leftValues, actualLeft⟩ := planned_call left i pcLeft valueA valueB
  obtain ⟨rightOut, replayRight, nextRight, rightValues, actualRight⟩ := planned_call right i pcRight valueA valueB
  have matched := publicInputs.current_addresses left.engine right.engine (pcLeft.trans pcRight.symm)
  have member : nativeCall i ∈ fieldCalls := by unfold nativeCall; exact List.getElem_mem _
  have leftReady := left.engine.code (.arithmetic (nativeCall i).operation)
  have rightReady := right.engine.code (.arithmetic (nativeCall i).operation)
  have fieldTiming := field_events_public matched (nativeCall i) member pcLeft left.engine.active right.engine.active leftReady rightReady
    (actualLeft ▸ leftValues.engine.active) (actualRight ▸ rightValues.engine.active)
  exact ⟨leftOut, rightOut, replayLeft, fieldTiming.symm ▸ replayRight, nextLeft, nextRight, leftValues, rightValues⟩

private def copySources : List (BitVec 5) := [19, 20, 28]
private def copyFlow : PublicFlow :=
  [(copyOne[0]!, 13#5 :: copySources), (copyOne[1]!, 14#5 :: 13#5 :: copySources)] ++
    fixedRegisters (14#5 :: 13#5 :: copySources) (copyOne.drop 2)

theorem copied_one_events_public {s t : State} (same : PublicAddresses s t)
    (liveS : (runDecoded copyOne s).status = .Running) (liveT : (runDecoded copyOne t).status = .Running) :
    decodedEvents copyOne s = decodedEvents copyOne t := by
  have registers : PublicRegisters copySources s t := by
    refine ⟨same.pc, same.stack, ?_⟩
    intro r member
    simp only [copySources, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with eq | eq | eq <;> subst r
    exacts [same.output, same.input, same.constants]
  have ops : operations copyFlow = copyOne := by decide +kernel
  have replay := paired_flow copyFlow registers (fun impossible => by cases impossible)
    (by decide +kernel) (ops.symm ▸ liveS) (ops.symm ▸ liveT)
  exact ops ▸ replay.1

end Crypto.P256.PointLoad.ARM64
