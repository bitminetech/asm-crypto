import Proofs.Ed25519PublicKey.ARM64QualifiedCaller

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_reg)

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

attribute [local irreducible] mulEntry encodeEntry

theorem scheduledMulDispatch {profile base root s}
    (ready : Dispatch base 48 s) (env : BorrowEnvironment (scope profile base root) (fun _ => True))
    (tick : Nat) :
    ∃ out events, Scheduled env tick s events out ∧ MulArguments base s out ∧
      events.length = 4 ∧
      (∀ p, (scope profile base root).protected p → out.mem.cells p = s.mem.cells p) ∧
      (∀ event ∈ events, CallAccess (scope profile base root) (observedAccessEvent event)) ∧
      events = mulEvents (view (scope profile base root) s) := by
  let small := view (scope profile base root) s
  have dispatch : Dispatch base 48 small := ⟨ready.pc, ready.alive, wrapperView ready.text⟩
  obtain ⟨args, serial⟩ := multiplyDispatch dispatch
  obtain ⟨out, run, cpu, _, _, owned⟩ := scheduleWrapper (tick := tick) serial env
  have reg (r : Reg) : out.readReg64 r = (mulEntry small).readReg64 r := by
    rw [← projection_read64 out, ← cpu, projection_read64]
  exact ⟨out, mulEvents small, run, ⟨(congrArg State.pc cpu).symm.trans args.pc,
    (reg .lr).trans args.link, (congrArg State.status cpu).symm.trans args.alive,
    (reg .x0).trans args.scalar, (reg .x1).trans args.point, (reg .x2).trans args.result,
    (congrArg State.sp cpu).symm.trans args.stack, (reg .x19).trans (args.savedOutput.trans (view_reg _ _ _))⟩, rfl,
    fun p held => run.keepsCells p held (fun event seen => mulEvents_noWrites small event seen p), owned, rfl⟩

theorem scheduledEncodeDispatch {profile base root s}
    (ready : Dispatch base 64 s) (env : BorrowEnvironment (scope profile base root) (fun _ => True))
    (tick : Nat) :
    ∃ out events, Scheduled env tick s events out ∧ EncodeArguments base s out ∧
      events.length = 3 ∧
      (∀ p, (scope profile base root).protected p → out.mem.cells p = s.mem.cells p) ∧
      (∀ event ∈ events, CallAccess (scope profile base root) (observedAccessEvent event)) ∧
      events = encodeEvents (view (scope profile base root) s) := by
  let small := view (scope profile base root) s
  have dispatch : Dispatch base 64 small := ⟨ready.pc, ready.alive, wrapperView ready.text⟩
  obtain ⟨args, serial⟩ := encodeDispatch dispatch
  obtain ⟨out, run, cpu, _, _, owned⟩ := scheduleWrapper (tick := tick) serial env
  have reg (r : Reg) : out.readReg64 r = (encodeEntry small).readReg64 r := by
    rw [← projection_read64 out, ← cpu, projection_read64]
  exact ⟨out, encodeEvents small, run, ⟨(congrArg State.pc cpu).symm.trans args.pc,
    (reg .lr).trans args.link, (congrArg State.status cpu).symm.trans args.alive,
    (reg .x0).trans args.point, (reg .x1).trans (args.result.trans (view_reg _ _ _)),
    (congrArg State.sp cpu).symm.trans args.stack⟩, rfl,
    fun p held => run.keepsCells p held (fun event seen => encodeEvents_noWrites small event seen p), owned, rfl⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
