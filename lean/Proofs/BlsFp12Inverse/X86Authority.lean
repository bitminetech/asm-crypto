import Proofs.BlsFp12Inverse.X86Linked
import Proofs.BlsFp12Mul.X86Authority

namespace Crypto.BlsFp12Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp6Mul.X86_64
  (Subset permits_weaken field_weaken modular_weaken scalar_weaken multiply_weaken)

private theorem addition_weaken {a b : Authority} (subset : Subset a b) {start curr out : Cpu} {events : List Event}
    (path : BlsFp2Add.X86_64.Path start a curr events out) :
    BlsFp2Add.X86_64.Path start b curr events out := by
  induction path with
  | nil s => exact .nil s
  | segment image head _ ih => exact .segment image (modular_weaken subset head) ih
  | call site live fetched placed target grants _ ih =>
    exact .call site live fetched placed target (permits_weaken subset grants) ih

private theorem subtract_weaken {a b : Authority} (subset : Subset a b) {start curr out : Cpu} {events : List Event}
    (path : BlsFp2Sub.X86_64.Path start a curr events out) :
    BlsFp2Sub.X86_64.Path start b curr events out := by
  induction path with
  | nil s => exact .nil s
  | segment image head _ ih => exact .segment image (field_weaken subset head) ih
  | call site live fetched placed target grants _ ih =>
    exact .call site live fetched placed target (permits_weaken subset grants) ih

private theorem nonresidue_weaken {a b : Authority} (subset : Subset a b) {start curr out : Cpu} {events : List Event}
    (path : BlsFp2MulNr.X86_64.Path start a curr events out) :
    BlsFp2MulNr.X86_64.Path start b curr events out := by
  induction path with
  | nil s => exact .nil s
  | segment image head _ ih => exact .segment image (field_weaken subset head) ih
  | modular head _ ih => exact .modular (modular_weaken subset head) ih
  | call site live fetched placed target grants _ ih =>
    exact .call site live fetched placed target (permits_weaken subset grants) ih

private theorem square_weaken {a b : Authority} (subset : Subset a b) {start curr out : Cpu} {events : List Event}
    (path : BlsFp2Square.X86_64.Path start a curr events out) :
    BlsFp2Square.X86_64.Path start b curr events out := by
  induction path with
  | nil s => exact .nil s
  | segment image head _ ih => exact .segment image (field_weaken subset head) ih
  | modular head _ ih => exact .modular (modular_weaken subset head) ih
  | montgomery head _ ih => exact .montgomery (scalar_weaken subset head) ih
  | call site live fetched placed target grants _ ih =>
    exact .call site live fetched placed target (permits_weaken subset grants) ih

private theorem inverse_weaken {a b : Authority} (subset : Subset a b) {base : Val}
    {curr out : Cpu} {events : List Event}
    (path : LinkedReplay (BlsFp2Inverse.X86_64.family base) a curr events out) :
    LinkedReplay (BlsFp2Inverse.X86_64.family base) b curr events out := by
  induction path with
  | nil => exact .nil _
  | @step s t image instr events data live fetch form seen grants rest ih =>
    exact .step (r := image) live fetch form seen (permits_weaken subset grants) ih

theorem fp6_inverse_weaken {a b : Authority} (subset : Subset a b) {start curr out : Cpu} {events : List Event}
    (path : BlsFp6Inverse.X86_64.Path start a curr events out) :
    BlsFp6Inverse.X86_64.Path start b curr events out := by
  induction path with
  | nil s => exact .nil s
  | localSegment head _ ih => exact .localSegment (field_weaken subset head) ih
  | call site offset live fetched placed target grants _ ih =>
    exact .call site offset live fetched placed target (permits_weaken subset grants) ih
  | multiply located head _ ih => exact .multiply located (multiply_weaken subset head) ih
  | add located head _ ih => exact .add located (addition_weaken subset head) ih
  | subtract located head _ ih => exact .subtract located (subtract_weaken subset head) ih
  | nonresidue located head _ ih => exact .nonresidue located (nonresidue_weaken subset head) ih
  | square located head _ ih => exact .square located (square_weaken subset head) ih
  | inverse head _ ih => exact .inverse (inverse_weaken subset head) ih

end Crypto.BlsFp12Inverse.X86_64
