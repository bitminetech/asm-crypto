import Proofs.AES128GCMAE.ARMSerial
import Proofs.AES128GCMAE.ARMPlatform

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.ARM64.Imported (InstructionObservation CPUProjection projection_read64 observedAccessEvent BorrowEnvironment)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)

def Invocation.Environment {base : Addr} (call : Invocation base) := BorrowEnvironment call.scope (fun _ => True)

theorem Result.of_scheduled {base : Addr} {call : Invocation base} {serial out : State}
    (result : Result call serial) (cpu : CPUProjection serial = CPUProjection out)
    (cells : Crypto.ARM64.Imported.SameCellsOn call.scope.protected serial.mem out.mem) : Result call out := by
  have value (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    rw [← projection_read64 out, ← projection_read64 serial, ← cpu]
  refine ⟨⟨(congrArg State.pc cpu).symm.trans result.abi.pc,
    (congrArg State.sp cpu).symm.trans result.abi.stack,
    (congrArg State.status cpu).symm.trans result.abi.running,
    fun i => (value _).trans (result.abi.saved i)⟩, (value _).trans result.status, ?_, ?_⟩
  · intro bytes returned
    obtain ⟨wellFormed, fits, encoding⟩ := result.output bytes returned
    exact ⟨wellFormed, fits, encoding.preserved wellFormed fits call.outputAccess.valid
      (fun p hit => (cells p (.inr (.inr hit))).symm)⟩
  · intro p good offStack offOutput
    exact (cells p good).symm.trans (result.frame p good offStack offOutput)

theorem scheduled_geometry {base : Addr} (call : Invocation base) (environment : call.Environment) :
    ∃ events out, LinkedSchedule (imageAt base) environment 0 call.cpu events out ∧ Result call out ∧
      RegisterFrame platformReserved call.cpu out ∧ events.length ≤ budget call ∧ ∀ e ∈ events, CallAccess call.scope (observedAccessEvent e) := by
  obtain ⟨events, serial, run, result, bounded⟩ := native_geometry call
  obtain ⟨out, scheduled, cpu, cells⟩ := run.scheduled environment call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  exact ⟨events, out, scheduled, result.of_scheduled cpu cells,
    (platform_frame run).of_projection cpu, bounded, run.borrowed_accesses call.permissions⟩

#print axioms scheduled_geometry
end Crypto.AES128GCMAE.ARM64
