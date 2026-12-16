import Proofs.KzgInterpolate.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI observedAccessEvent)
open Crypto.HMACSHA256.ARM64 (frameReturnEvents)
open Crypto.HMACSHA256 (BorrowedNative)

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

theorem execution_framed {base : Word} {c : FullCall base} {env : Context c}
    {trace : List InstructionObservation} {out : State} (run : specification.scheduled c env trace out) :
    ∃ (pre inner inv scale : List InstructionObservation) (mid x y w z : State),
    trace = traceOf base c.cpu pre inv scale ∧
    (∃ (before roots prepare reverse setup : List InstructionObservation)
      (entry middle ready reversed u : State),
      pre = (((((before ++ roots) ++ prepare) ++ reverse) ++ setup) ++ inner) ∧
      FramedPhase env.memory.restrict env.fpcr 0 c.cpu before entry ∧
      FramedPhase env.memory.restrict env.fpcr before.length entry roots middle ∧
      FramedPhase env.memory.restrict env.fpcr (before.length + roots.length) middle prepare ready ∧
      (∃ wrapper : ReversalWrapper (mid := middle) c.ready env.memory.restrict (before.length + roots.length) prepare ready,
        Nonempty (ReversalRun wrapper env.fpcr reverse reversed)) ∧
      FramedPhase env.memory.restrict env.fpcr (before.length + roots.length + prepare.length + reverse.length) reversed setup u ∧
      Fft.ARM64.FramedSchedule (Fft.ARM64.imageAt (fftBase base)) env.memory.restrict Fft.ARM64.modelStep
        (Fft.ARM64.modelEnvironment env.memory.restrict) (before.length + roots.length + prepare.length + reverse.length + setup.length)
        ⟨u,env.fpcr⟩ inner ⟨mid,env.fpcr⟩) ∧
    FramedPhase env.memory.restrict env.fpcr pre.length mid (invertWrapperTrace base (localStack c.cpu)) x ∧
    FramedSchedule (FrInverse.Qualified.ARM64.imageAt (invertBase base)) env.memory modelStep
      (modelEnvironment env.memory) (pre.length + 3) ⟨x,env.fpcr⟩ inv ⟨y,env.fpcr⟩ ∧
    FramedPhase env.memory.restrict env.fpcr (pre.length + 3 + inv.length) y (shiftWrapperTrace base (localStack c.cpu)) w ∧
    FramedSchedule (ShiftVals.ARM64.imageAt (shiftBase base)) env.memory.restrict modelStep
      (modelEnvironment env.memory.restrict) (pre.length + 3 + inv.length + 4) ⟨w,env.fpcr⟩ scale ⟨z,env.fpcr⟩ ∧
    FramedPhase env.memory.restrict env.fpcr (pre.length + 3 + inv.length + 4 + scale.length) z
      (frameReturnEvents (base + 116#64) (localStack c.cpu) 96 (c.cpu.readReg64 .lr)) out := by
  obtain ⟨pre,inv,scale,rfl,⟨r⟩⟩ := run
  exact ⟨pre,r.inner,inv,scale,r.mid,r.u,r.v,r.w,r.z,rfl,r.early.framed,
    lift_schedule r.first.path _,r.inverse.framed,lift_schedule r.second.path _,r.shift.framed,
    lift_schedule r.last.scheduled _⟩
#print axioms execution_framed
end Crypto.Kzg.Interpolate.ARM64
