import Proofs.AES128GHASH.X86.CallReplay

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Environment Event ReportedAccess platformState)
open Crypto.Keccak256 (byteLength)

theorem Replay.count {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr}
    {events : List Event} (run : Replay base auth s ops events out) :
    events.length = ops.length := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

attribute [local irreducible] runCall

theorem scheduled_call {base : Val} (call : Invocation base)
    (env : Environment (callScope base call.cpu)) :
    ∃ out events, ScheduledExecution base call.authority env 0 call.cpu events out ∧
      events.length = (callCode (count call.cpu).toNat).length ∧ Result call out ∧
      (∀ e ∈ events, CallAccess (callScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      Replay base call.authority call.cpu (callCode (count call.cpu).toNat) events (runCall call.cpu) := by
  obtain ⟨events, serial⟩ := replay_call call
  have codeProtected (j : Nat) (within : j < byteLength imageBytes) :
      (callScope base call.cpu).protected (base + BitVec.ofNat 64 j) :=
    call.scope.exec _ (call.code.code j within).2
  obtain ⟨memory, actual, borrowed⟩ := serial.scheduled env call.scope codeProtected 0
    call.cpu.mem (fun _ _ => rfl)
  let serialOut := runCall call.cpu
  let out : Cpu := {serialOut with mem := memory}
  have result := run_call_correct call
  have words : (limbsAt out.mem (yRegion call.cpu).base).pack =
      (limbsAt serialOut.mem (yRegion call.cpu).base).pack := by
    apply limbsAt_congr
    intro i inside
    exact (borrowed _ (.inr (.inl (caller_region_contains_offset _ call.stateValid i inside))))
  have correct : Result call out :=
    ⟨words.trans result.output, result.live, result.returnPc, result.rsp, result.saved,
      serial.keeps_platform, fun p held awayY awayStack =>
        (borrowed p held).trans (result.frame p held awayY awayStack)⟩
  exact ⟨out, events, actual, serial.count, correct, serial.borrowed_accesses call.scope, serial⟩

#print axioms scheduled_call
end AES128GHASH.X86_64
