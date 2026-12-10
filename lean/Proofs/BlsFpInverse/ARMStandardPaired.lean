import Proofs.BlsFpInverse.ARMStandardPublicPower

namespace Crypto.BlsFpInverse.ARM64.Standard

open Crypto.BlsFpInverse.Standard

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpSqrt.ARM64 (reported setStatus status_effect)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restore_code_events frameReturnEvents)
open Crypto.Poly1305.ARM64 (Replay)

private def exitEvents (pc sp link : Address) : List InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, []⟩ :: frameReturnEvents (pc + 4#64) sp 96#64 link

private theorem exit_events {base : Address} {c : Invocation base} {s : State}
    (value : Powered c s) {prior : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) c.cpu prior s) :
    decodedEvents exit s = exitEvents (base + 48#64) (c.cpu.sp - 96#64) (c.cpu.readReg64 .lr) := by
  obtain ⟨aligned, reads⟩ := saved_readable value walk
  have loadedLink : (reported s 0).mem.read64 ((reported s 0).sp + 8#64) = c.cpu.readReg64 .lr :=
    saved_word value 1
  rw [exit_shape, decodedEvents_append, status_effect, restore_code_events (reported s 0) 96#64 aligned reads, loadedLink]
  change exitEvents s.pc s.sp (c.cpu.readReg64 .lr) = _
  rw [value.pc, value.stack]

def instructionBound : Nat := 230000 + 20

theorem paired {base : Address} {c d : Invocation base} (same : SamePublic c d) :
    ∃ outS outT trace, trace.length ≤ instructionBound ∧
      LinkedExecution (imageAt base) c.cpu trace outS ∧
      LinkedExecution (imageAt base) d.cpu trace outT ∧
      SerialResult c outS ∧ SerialResult d outT := by
  obtain ⟨early, earlyN, enterS, enterT⟩ := entered_pair same
  obtain ⟨s, t, power, powerN, powerS, powerT, valueS, valueT⟩ := power_pair same enterS enterT
  have left := enterS.append powerS
  have right := enterT.append powerT
  obtain ⟨finalS, replayS, returnS⟩ := return_path valueS left
  obtain ⟨finalT, replayT, returnT⟩ := return_path valueT right
  have observed : finalS = finalT := by
    rw [replayS.decoded_events, replayT.decoded_events, exit_events valueS left,
      exit_events valueT right, same.stack, same.link]
  have finalN : finalS.length = 8 := by
    rw [replayS.event_count]
    decide +kernel
  refine ⟨_, _, _, ?_, left.append returnS, right.append (observed.symm ▸ returnT),
    serial_result valueS, serial_result valueT⟩
  simp only [List.length_append, earlyN, finalN, instructionBound]
  omega

end Crypto.BlsFpInverse.ARM64.Standard
