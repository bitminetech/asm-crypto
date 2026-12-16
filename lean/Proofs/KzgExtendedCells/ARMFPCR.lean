import Proofs.KzgExtendedCells.ARMEqual

set_option autoImplicit false
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (lift_schedule)

theorem execution_framed {base : Word} {a : Call base} {env : Ambient a}
    {events : Trace} {out : State} (run : specification.scheduled a env events out) :
    ∃ es f u, events = es ++ f ∧ History a env es u ∧ Loop base a.cpu u 8192 ∧
      FramedPhase env.memory env.fpcr es.length u f out := run

theorem wrapper_framed {base : Word} {s u out : State} {env : Environment base s}
    {tick : Nat} {events : Trace} (run : Step env tick u events out) (fpcr : BitVec 32) :
    FramedPhase env fpcr tick u events out := lift_schedule run.path fpcr

#print axioms execution_framed
#print axioms wrapper_framed
end Crypto.Kzg.ExtendedCells.ARM64
