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
      ∀ event ∈ events, CallAccess (scope profile base root) (observedAccessEvent event) := by
  let small := view (scope profile base root) s
  have dispatch : Dispatch base 48 small := ⟨ready.pc, ready.alive, wrapperView ready.text⟩
  obtain ⟨args, events, serial⟩ := multiplyDispatch dispatch
  obtain ⟨out, run, cpu, _, owned⟩ := scheduleWrapper (tick := tick) serial env
  have reg (r : Reg) : out.readReg64 r = (mulEntry small).readReg64 r := by
    rw [← projection_read64 out, ← cpu, projection_read64]
  exact ⟨out, events, run, ⟨(congrArg State.pc cpu).symm.trans args.pc,
    (reg .lr).trans args.link, (congrArg State.status cpu).symm.trans args.alive,
    (reg .x0).trans args.scalar, (reg .x1).trans args.point, (reg .x2).trans args.result,
    (congrArg State.sp cpu).symm.trans args.stack, (reg .x19).trans (args.savedOutput.trans (view_reg _ _ _))⟩, owned⟩

theorem scheduledEncodeDispatch {profile base root s}
    (ready : Dispatch base 64 s) (env : BorrowEnvironment (scope profile base root) (fun _ => True))
    (tick : Nat) :
    ∃ out events, Scheduled env tick s events out ∧ EncodeArguments base s out ∧
      ∀ event ∈ events, CallAccess (scope profile base root) (observedAccessEvent event) := by
  let small := view (scope profile base root) s
  have dispatch : Dispatch base 64 small := ⟨ready.pc, ready.alive, wrapperView ready.text⟩
  obtain ⟨args, events, serial⟩ := encodeDispatch dispatch
  obtain ⟨out, run, cpu, _, owned⟩ := scheduleWrapper (tick := tick) serial env
  have reg (r : Reg) : out.readReg64 r = (encodeEntry small).readReg64 r := by
    rw [← projection_read64 out, ← cpu, projection_read64]
  exact ⟨out, events, run, ⟨(congrArg State.pc cpu).symm.trans args.pc,
    (reg .lr).trans args.link, (congrArg State.status cpu).symm.trans args.alive,
    (reg .x0).trans args.point, (reg .x1).trans (args.result.trans (view_reg _ _ _)),
    (congrArg State.sp cpu).symm.trans args.stack⟩, owned⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
