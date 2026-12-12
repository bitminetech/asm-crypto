import Proofs.Ed25519PointDecode.RISCV64PrefixReplay
import Proofs.Ed25519PointEncode.RISCV64FieldValue

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.RISCV64 (heldField)
open PointEncode (Encoding)

structure FieldStore (base : Addr) (s : CPU) (fields : Fields Encoding) : Prop where
  locals : ∀ offset, LocalSlot (.stack offset) → fieldAt s (localField s offset).base = fields offset
  literals : ∀ offset, SourceSlot (.literal offset) →
    fieldAt s (base + BitVec.ofNat 64 offset) = literalValue fieldOperations offset

theorem FieldStore.read {base : Addr} {s : CPU} {fields : Fields Encoding}
    (store : FieldStore base s fields) (arg : Argument) (slot : SourceSlot arg) :
    fieldAt s (arg.address base s) = arg.value fieldOperations fields 0 := by
  cases arg with
  | stack n => exact store.locals n slot
  | literal n => exact store.literals n slot
  | regOffset => exact False.elim slot

theorem stage_destination {base : Addr} {s : CPU} {i : Fin candidateStages.size}
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) :
    destination (childEntry s i) (stageAt i).call = (stageAt i).writeSlot.address base s := by
  obtain ⟨_, right, out⟩ := stage_input_binding base s i pc
  unfold destination FieldStage.writeSlot
  by_cases freeze : (stageAt i).call = .freeze
  · simp only [freeze, if_pos]
    exact right
  · simp only [freeze]
    exact out freeze

set_option maxRecDepth 16000 in
theorem FieldStore.update {base : Addr} {root : BorrowScope} {s out : CPU}
    {events : List (List Access)} {i : Fin candidateStages.size} {fields : Fields Encoding}
    (store : FieldStore base s fields) (localStage : LocalStage i)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (placement : PrefixFieldPlacement base s) (scratch : PowerScratch base s)
    (step : FieldStageRun base root i s out events) :
    FieldStore base out ((stageAt i).eval fieldOperations fields 0) := by
  obtain ⟨dst, lhs, rhs⟩ := local_stage_slots i localStage
  have placed := stage_destination pc
  have bytes := nativeFieldResult pc fields 0 (store.read _ lhs) (fun op => store.read _ (rhs op)) step.value
  have frame (arg : Argument) (slot : SourceSlot arg) (different : (stageAt i).writeSlot ≠ arg) :
      fieldAt out (arg.address base s) = fieldAt s (arg.address base s) := by
    apply heldField (placement.sourceSlots slot).1 rfl
    intro p inSlot
    apply step.keeps p
    · rw [placed]
      exact fun target => placement.separateSlots dst slot different p ⟨target, inSlot⟩
    · exact fun writes => scratch.inputs arg slot p ⟨writes, inSlot⟩
  constructor
  · intro offset slot
    change fieldAt out (out.reg 2#5 + BitVec.ofNat 64 offset) = _
    rw [step.sp]
    unfold FieldStage.eval
    by_cases same : (stageAt i).writeSlot = .stack offset
    · rw [if_pos same]
      rw [same] at bytes
      exact bytes
    · rw [if_neg same]
      exact (frame (.stack offset) slot same).trans (store.locals offset slot)
  · intro offset slot
    have different : (stageAt i).writeSlot ≠ .literal offset := by
      intro same
      rw [same] at dst
      exact dst
    exact (frame (.literal offset) slot different).trans (store.literals offset slot)

end Crypto.Ed25519.PointDecode.RISCV64
