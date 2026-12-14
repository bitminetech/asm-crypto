import Proofs.BlsFp12Inverse.X86Linked
import Proofs.BlsFp6Inverse.X86ChildBounds

namespace Crypto.BlsFp12Inverse.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp6Mul.X86_64
  (Subset permits_weaken field_weaken)
open Crypto.BlsFp6Inverse.X86_64 (weaken_replay)

theorem fp6_inverse_weaken {a b : Authority} (subset : Subset a b) {start curr out : Cpu} {events : List Event}
    (path : BlsFp6Inverse.X86_64.Path start a curr events out) :
    BlsFp6Inverse.X86_64.Path start b curr events out := by
  induction path with
  | nil s => exact .nil s
  | localSegment head _ ih => exact .localSegment (field_weaken subset head) ih
  | call site offset live fetched placed target grants _ ih =>
    exact .call site offset live fetched placed target (permits_weaken subset grants) ih
  | multiply located head _ ih => exact .multiply located (weaken_replay subset head) ih
  | add located head _ ih => exact .add located (weaken_replay subset head) ih
  | subtract located head _ ih => exact .subtract located (weaken_replay subset head) ih
  | nonresidue located head _ ih => exact .nonresidue located (weaken_replay subset head) ih
  | square located head _ ih => exact .square located (weaken_replay subset head) ih
  | inverse head _ ih => exact .inverse (weaken_replay subset head) ih

end Crypto.BlsFp12Inverse.X86_64
