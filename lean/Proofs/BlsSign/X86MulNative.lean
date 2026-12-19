import Proofs.BlsG2Mul.X86StandardOriginal
import Proofs.BlsG2Mul.X86StandardSerial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsSign.X86_64.Multiplier
open X86
open Crypto.X86_64 (Event)
open Crypto.BlsG2Mul.Standard.X86_64
variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c d : Resources base} {s t : Cpu} {e f : List Event}

abbrev mulRoute (c : Resources base) (s : Cpu) (e : List Event) := CallRoute (clip c) s e

theorem mul_path (c : Resources base) :
    ∃ s e, Path c.cpu (clip c).authority c.cpu e s ∧ mulRoute c s e ∧ CallResult (clip c) s :=
  native_call (clip c)

theorem mul_count (h : mulRoute c s e) : e.length = stepsBound := call_count h

theorem mul_public (h : mulRoute c s e) (j : mulRoute d t f)
    (same : Same c.cpu d.cpu) : e = f :=
  call_events h j ⟨same.stack,same.src,same.key,same.dst,same.link⟩

#print axioms mul_path
#print axioms mul_count
#print axioms mul_public

end Crypto.BlsSign.X86_64.Multiplier
