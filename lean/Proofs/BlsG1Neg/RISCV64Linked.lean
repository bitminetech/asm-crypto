import Proofs.BlsG1Neg.RISCV64WrapperReplay
import Proofs.BlsFpNeg.RISCV64Replay

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.RISCV64 (Access Access.Within Addr BorrowAgreement CPU MemorySchedule)
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution)
open Crypto.Keccak256 (byteLength)

abbrev fpCode := Crypto.BlsFpNeg.riscvInstructions
abbrev fpProgram := Crypto.BlsFpNeg.RISCV64.program

structure Path (base : Addr) (initial outgoing resumed final : CPU) (wrapper : List Op)
    (before callee after : List (List Access)) : Prop where
  setup : Replay riscvInstructions base initial wrapper before outgoing
  field : Replay fpCode (calleeBase base) outgoing fpProgram callee resumed
  finish : Replay riscvInstructions base resumed afterCall after final

theorem Path.scheduled {base : Addr} {initial outgoing resumed final live : CPU}
    {wrapper : List Op} {before callee after : List (List Access)}
    (path : Path base initial outgoing resumed final wrapper before callee after)
    {P : Addr → Prop} (schedule : MemorySchedule P) (tick : Nat)
    (same : BorrowAgreement P initial live)
    (accessHeld : ∀ event ∈ before ++ callee ++ after, ∀ access ∈ event, access.Within P)
    (wrapperHeld : ∀ i < byteLength riscvInstructions, P (base + BitVec.ofNat 64 i))
    (calleeHeld : ∀ i < byteLength fpCode, P (calleeBase base + BitVec.ofNat 64 i)) :
    ∃ outgoingLive resumedLive finalLive,
      ScheduledExecution riscvInstructions base schedule tick live wrapper before outgoingLive ∧
      ScheduledExecution fpCode (calleeBase base) schedule (tick + before.length)
        outgoingLive fpProgram callee resumedLive ∧
      ScheduledExecution riscvInstructions base schedule (tick + before.length + callee.length)
        resumedLive afterCall after finalLive ∧
      BorrowAgreement P final finalLive := by
  obtain ⟨first, setup, sameFirst⟩ := path.setup.scheduled schedule tick same
    (fun e h => accessHeld e (List.mem_append_left _ (List.mem_append_left _ h))) wrapperHeld
  obtain ⟨second, field, sameSecond⟩ := path.field.scheduled schedule (tick + before.length) sameFirst
    (fun e h => accessHeld e (List.mem_append_left _ (List.mem_append_right _ h))) calleeHeld
  obtain ⟨last, finish, sameFinal⟩ := path.finish.scheduled schedule
    (tick + before.length + callee.length) sameSecond
    (fun e h => accessHeld e (List.mem_append_right _ h)) wrapperHeld
  exact ⟨first, second, last, setup, field, finish, sameFinal⟩

end Crypto.BlsG1Neg.RISCV64
