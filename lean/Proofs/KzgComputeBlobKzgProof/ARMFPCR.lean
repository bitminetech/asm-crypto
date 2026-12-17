import Proofs.KzgComputeBlobKzgProof.ARMEqual

set_option autoImplicit false
namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64
open Arm64 (State)

theorem execution_framed {base : Word} {a : Call base} {env : Ambient a}
    {events : Trace} {out : State} (run : specification.scheduled a env events out) :
    ∃ es f u, events = es ++ f ∧ History a.variant a.ready env.memory env.fpcr es u ∧
      FramedPhase env.memory env.fpcr es.length u f out := run

#print axioms execution_framed
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
