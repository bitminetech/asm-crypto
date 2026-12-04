import Proofs.BlsG1Neg.RISCV64Linked
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.RISCV64.Generated.SailBlsFpNegDecode
import Proofs.RISCV64.Generated.SailBlsG1NegDecode

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.RISCV64 (Addr Access CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op ScheduledExecution SailScheduleFacts decodeChunk)
open LeanRV64D

private theorem append_retirements {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {machine middle final : Machine} {s t out : CPU}
    {before after : List (List Access)}
    (first : OpSchedule polyInstruction Op.width Op.step Op.accesses env tick machine s before middle t)
    (last : OpSchedule polyInstruction Op.width Op.step Op.accesses env (tick + before.length) middle t after final out) :
    OpSchedule polyInstruction Op.width Op.step Op.accesses env tick machine s (before ++ after) final out := by
  induction first with
  | nil => exact last
  | @cons tick machine next final s middle op ast rest decoded admits step _ ih =>
    apply OpSchedule.cons decoded admits step
    apply ih
    simpa only [List.length_cons, show tick + (rest.length + 1) = tick + 1 + rest.length by omega] using last

theorem wrapper_valid :
    (riscvInstructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem callee_valid :
    (fpCode.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem wrapper_certificate (m : Machine) (i : Nat) (profile : DecodeProfile m) (inside : i < riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions m i := by
  apply blsG1NegDecode m profile
  rw [show blsG1NegStarts = List.range riscvInstructions.length by decide +kernel]
  exact List.mem_range.mpr inside

theorem callee_certificate (m : Machine) (i : Nat) (profile : DecodeProfile m) (inside : i < fpCode.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk fpCode m i := by
  apply blsFpNegDecode m profile
  rw [show blsFpNegStarts = List.range fpCode.length by decide +kernel]
  exact List.mem_range.mpr inside

theorem code_frame {bytes : List (Array UInt8)} {base : Addr} {P : Addr → Prop}
    {env : MemorySchedule P} {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)}
    (run : ScheduledExecution bytes base env tick s ops events out) :
    ScheduledCodeFrame env tick s out := by
  induction run with
  | nil => exact .nil _ _
  | step _ grants _ ih =>
    refine .step (Op.permissions _ _) ?_ ih
    intro p executable
    exact Op.protected_cell _ _ p grants (by simp [executable])

theorem scheduled_to_sail {base : Addr} {initial outgoing resumed final : CPU} {wrapper : List Op}
    {before callee after : List (List Access)} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m : Machine}
    (setup : ScheduledExecution riscvInstructions base env tick initial wrapper before outgoing)
    (field : ScheduledExecution fpCode (calleeBase base) env (tick + before.length)
      outgoing fpProgram callee resumed)
    (finish : ScheduledExecution riscvInstructions base env (tick + before.length + callee.length)
      resumed afterCall after final)
    (setupFacts : SailScheduleFacts riscvInstructions base env tick initial wrapper)
    (fieldFacts : SailScheduleFacts fpCode (calleeBase base) env (tick + before.length) outgoing fpProgram)
    (finishFacts : SailScheduleFacts riscvInstructions base env (tick + before.length + callee.length) resumed afterCall)
    (board : ScalarBoard m) (initialView : StateAgrees m initial) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m initial
      (before ++ callee ++ after) actual final ∧ StateAgrees actual final ∧ SystemRegistersAgree m actual := by
  obtain ⟨entered, setupRun, enteredView, enteredSystem⟩ :=
    setup.to_sail setupFacts wrapper_valid wrapper_certificate board initialView
  obtain ⟨returned, fieldRun, returnedView, returnedSystem⟩ :=
    field.to_sail fieldFacts callee_valid callee_certificate (board.of_system enteredSystem) enteredView
  have kept := enteredSystem.trans returnedSystem
  obtain ⟨actual, finishRun, actualView, actualSystem⟩ :=
    finish.to_sail finishFacts wrapper_valid wrapper_certificate (board.of_system kept) returnedView
  have firstTwo := append_retirements setupRun fieldRun
  have last : OpSchedule polyInstruction Op.width Op.step Op.accesses env
      (tick + (before ++ callee).length) returned resumed after actual final := by
    simpa only [List.length_append, Nat.add_assoc] using finishRun
  exact ⟨actual, append_retirements firstTwo last, actualView, kept.trans actualSystem⟩

theorem linked_to_sail {base : Addr} {initial outgoing resumed final : CPU} {wrapper : List Op}
    {before callee after : List (List Access)} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m : Machine}
    (setup : ScheduledExecution riscvInstructions base env tick initial wrapper before outgoing)
    (field : ScheduledExecution fpCode (calleeBase base) env (tick + before.length)
      outgoing fpProgram callee resumed)
    (finish : ScheduledExecution riscvInstructions base env (tick + before.length + callee.length)
      resumed afterCall after final)
    (wrapperPlacement : ScheduledCode env riscvInstructions base initial)
    (calleePlacement : ScheduledCode env fpCode (calleeBase base) initial)
    (windows : ∀ e ∈ before ++ callee ++ after, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2)
    (board : ScalarBoard m) (initialView : StateAgrees m initial) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m initial
      (before ++ callee ++ after) actual final ∧ StateAgrees actual final ∧ SystemRegistersAgree m actual := by
  have setupFrame := code_frame setup
  have fieldFrame := code_frame field
  have calleePlaced := setupFrame.keep calleePlacement
  have wrapperPlaced := fieldFrame.keep (setupFrame.keep wrapperPlacement)
  exact scheduled_to_sail setup field finish
    (setup.placement wrapperPlacement.image wrapperPlacement.place wrapperPlacement.held wrapperPlacement.executable
      (fun e h => windows e (List.mem_append_left _ (List.mem_append_left _ h))))
    (field.placement calleePlaced.image calleePlaced.place calleePlaced.held calleePlaced.executable
      (fun e h => windows e (List.mem_append_left _ (List.mem_append_right _ h))))
    (finish.placement wrapperPlaced.image wrapperPlaced.place wrapperPlaced.held wrapperPlaced.executable
      (fun e h => windows e (List.mem_append_right _ h)))
    board initialView

end Crypto.BlsG1Neg.RISCV64
