import Proofs.SHA512Final.ARM64Equal

namespace Crypto.SHA512Update.ARM64

open Crypto.Baseline (BorrowScope)
open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported
  (BorrowEnvironment CPUProjection SameCellsOn projection_read64)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.SHA512Final.ARM64 (FramedSchedule framed_schedule)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)

theorem native_schedule {scope : BorrowScope} {s out : Arm64.State} {events}
    (path : LinkedReplay s events out) (permissions : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : Arm64.State)
    (projected : CPUProjection s = CPUProjection actual)
    (sharedCells : SameCellsOn scope.protected s.mem actual.mem)
    (abi : OrdinaryABI s out) :
    ∃ final, (∀ fpcr, FramedSchedule env tick ⟨actual, fpcr⟩ events ⟨final, fpcr⟩) ∧
      CPUProjection out = CPUProjection final ∧ SameCellsOn scope.protected out.mem final.mem ∧
      OrdinaryABI actual final ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  obtain ⟨final, steps, regs, cells⟩ := path.scheduled env permissions tick actual projected sharedCells
  have initialReg (r : Arm64.Reg) : s.readReg64 r = actual.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun c => c.readReg64 r) projected
  have finalReg (r : Arm64.Reg) : out.readReg64 r = final.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun c => c.readReg64 r) regs
  have initialStack : s.sp = actual.sp := by
    change (CPUProjection s).sp = (CPUProjection actual).sp
    exact congrArg Arm64.State.sp projected
  have finalStack : out.sp = final.sp := by
    change (CPUProjection out).sp = (CPUProjection final).sp
    exact congrArg Arm64.State.sp regs
  have finalPC : out.pc = final.pc := by
    change (CPUProjection out).pc = (CPUProjection final).pc
    exact congrArg Arm64.State.pc regs
  have finalStatus : out.status = final.status := by
    change (CPUProjection out).status = (CPUProjection final).status
    exact congrArg Arm64.State.status regs
  have scheduledABI : OrdinaryABI actual final :=
    ⟨finalStack.symm.trans (abi.stack.trans initialStack),
      finalPC.symm.trans (abi.returnPC.trans (initialReg .lr)),
      fun i => (finalReg _).symm.trans ((abi.saved i).trans (initialReg _)),
      (finalReg _).symm.trans abi.status, finalStatus.symm.trans abi.live⟩
  refine ⟨final, framed_schedule steps, regs, cells, scheduledABI, ?_⟩
  intro p shared outside
  exact (cells p (.inl shared)).symm.trans
    ((path.frame_outside_exclusive permissions p outside).trans (sharedCells p (.inl shared)))

end Crypto.SHA512Update.ARM64
