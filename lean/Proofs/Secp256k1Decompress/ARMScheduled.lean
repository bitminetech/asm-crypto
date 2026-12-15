import Proofs.Secp256k1Decompress.ARMPlatform
import Proofs.Secp256k1Decompress.ARMOutcome

namespace Crypto.Secp256k1.Decompress.ARM64

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Arm64 (State)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation ModeledCPUABI SameCellsOn
  nonvolatile observedAccessEvent projection_read64 caller_region_contains_offset read8_of_cell)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (callerLeave modeled_abi_from_saved)
open Crypto.Baseline

set_option maxRecDepth 23000
set_option maxHeartbeats 240000

attribute [local irreducible] agrees

theorem scheduled_fpcr {base : Address} (c : Call base) (env : c.Environment) {out : Arm64.State}
    {events : List InstructionObservation}
    (scheduled : Crypto.ARM64.Linked.LinkedSchedule (imagesAt base) env 0 c.cpu events out)
    (fpcr : BitVec 32) : FramedSchedule (imagesAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  lift_schedule scheduled fpcr

def Executed {base : Address} (c : Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imagesAt base) env 0 c.cpu events out ∧
  ∀ fpcr, FramedSchedule (imagesAt base) env modelStep (modelEnvironment env) 0
    ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩


theorem realize {base : Address} (c : Call base) (env : c.Environment) {u ideal : State}
    {events : List InstructionObservation} (path : LinkedExecution (imagesAt base) c.cpu events ideal)
    (d : Result base c.cpu u) (r : Returned c.cpu u ideal) :
    ∃ actual, Executed c env events actual ∧ Outcome c actual ∧
      ∀ event ∈ events, CallAccess (borrowScope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨actual,run,cpu,cells⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have reg (r : Arm64.Reg) : actual.readReg64 r = ideal.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun state : State => state.readReg64 r) cpu).symm
  have abi := modeled_abi_from_saved (platform_frame path) r.stack r.saved
  have mem (p) (hit : (borrowScope base c.cpu).protected p) : actual.mem.cells p = u.mem.cells p :=
    (cells p hit).symm.trans (by rw [r.memory])
  refine ⟨actual,⟨run,scheduled_fpcr c env run⟩,⟨?_,(congrArg State.sp cpu).symm.trans r.stack,
    (congrArg State.pc cpu).symm.trans r.pc,fun i => (reg _).trans (r.saved i),
    (congrArg State.status cpu).symm.trans r.live,?_,?_⟩,path.borrowed_accesses c.permissions⟩
  · exact d.value.transfer ((reg _).trans r.status) c.invocation.output.valid
      (fun p h => mem p (.inr (.inr h)))
  · have saved : nonvolatile actual = nonvolatile ideal := by funext i; exact reg _
    exact ⟨saved.trans abi.nonvolatile,(congrArg State.sp cpu).symm.trans abi.stack,
      (congrArg State.vregs cpu).symm.trans abi.vectors,(congrArg State.fpsr cpu).symm.trans abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans abi.threadPointer⟩
  · intro p held ex
    exact (mem p held).trans (d.unchanged p (fun hit => ex (.inl hit)) (fun hit => ex (.inr hit)))

end Crypto.Secp256k1.Decompress.ARM64
