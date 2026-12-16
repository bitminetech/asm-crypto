import Proofs.KzgEvalToCoeff.ARMEqual

set_option autoImplicit false

namespace Crypto.Kzg.EvalToCoeff.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

private abbrev FramedPhase {base : Word} {s : State} (env : Environment base s)
    (fpcr : BitVec 32) (tick : Nat) (before : State) (events : List InstructionObservation) (after : State) :=
  FramedSchedule (imageAt base) env modelStep (modelEnvironment env) tick ⟨before, fpcr⟩ events ⟨after, fpcr⟩

theorem execution_framed {base : Word} {c : Call base} {env : Ambient c}
    {trace : List InstructionObservation} {out : State} (run : specification.scheduled c env trace out) :
    ∃ inner, ∃ (before roots prepare reverse setup finish : List InstructionObservation)
      (entry middle ready reversed u after : State),
      trace = ((((((before ++ roots) ++ prepare) ++ reverse) ++ setup) ++ inner) ++ finish) ∧
      FramedPhase env.memory env.fpcr 0 c.cpu before entry ∧
      FramedPhase env.memory env.fpcr before.length entry roots middle ∧
      FramedPhase env.memory env.fpcr (before.length + roots.length) middle prepare ready ∧
      (∃ wrapper : ReversalWrapper (mid := middle) c.ready env.memory (before.length + roots.length) prepare ready,
        Nonempty (ReversalRun wrapper env.fpcr reverse reversed)) ∧
      FramedPhase env.memory env.fpcr (before.length + roots.length + prepare.length + reverse.length) reversed setup u ∧
      Fft.ARM64.FramedSchedule (Fft.ARM64.imageAt (fftBase base)) env.memory Fft.ARM64.modelStep
        (Fft.ARM64.modelEnvironment env.memory) (before.length + roots.length + prepare.length + reverse.length + setup.length)
        ⟨u,env.fpcr⟩ inner ⟨after,env.fpcr⟩ ∧
      FramedPhase env.memory env.fpcr
        (before.length + roots.length + prepare.length + reverse.length + setup.length + inner.length) after finish out := by
  obtain ⟨inner, h⟩ := run
  exact ⟨inner, h.framed⟩

end Crypto.Kzg.EvalToCoeff.ARM64
