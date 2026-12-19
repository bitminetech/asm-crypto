import Proofs.BlsMillerLoop.X86FieldEntry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.X86_64 (Event)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken field_weaken restriction_subset restrict)

variable [FeatureProfile] {start s t : Cpu} {a b : Authority} {trace : List Event}

local instance : BlsFp6Inverse.X86_64.FeatureProfile := ⟨BlsG2Double.X86_64.hasADX⟩

theorem widen_square (rights : Subset a b)
    (run : BlsFp12Square.X86_64.Path start a s trace t) : BlsFp12Square.X86_64.Path start b s trace t := by
  induction run with
  | nil => exact .nil _
  | call site off live fetch pos target grants _ ih =>
    exact .call site off live fetch pos target (permits_weaken rights grants) ih
  | localSegment p _ ih => exact .localSegment (field_weaken rights p) ih
  | multiply pc p _ ih => exact .multiply pc (BlsFp12Square.X86_64.Product.weaken rights p) ih
  | subtract pc p _ ih => exact .subtract pc (BlsFp6Inverse.X86_64.weaken_replay rights p) ih
  | add pc p _ ih => exact .add pc (BlsFp6Inverse.X86_64.weaken_replay rights p) ih
  | rotate pc p _ ih => exact .rotate pc (BlsFp6Inverse.X86_64.weaken_replay rights p) ih

theorem lift_square {child : Cpu} (pc : child.rip = squareBase start.rip)
    (grant : a = restrict b (BlsFp12Square.X86_64.scope child))
    (path : BlsFp12Square.X86_64.Path child a s trace t) : Path start b s trace t := by
  subst a
  exact .square pc (widen_square (restriction_subset _ _) path)

theorem widen_line (rights : Subset a b)
    (run : BlsFp12MulLineStandard.X86_64.Path start a s trace t) : BlsFp12MulLineStandard.X86_64.Path start b s trace t := by
  induction run with
  | nil => exact .nil _
  | call site off live fetch pos target grants _ ih =>
    exact .call site off live fetch pos target (permits_weaken rights grants) ih
  | localSegment p _ ih => exact .localSegment (field_weaken rights p) ih
  | multiply pc p _ ih => exact .multiply pc (BlsFp12MulLineStandard.X86_64.weaken_replay rights p) ih
  | add pc p _ ih => exact .add pc (BlsFp12MulLineStandard.X86_64.weaken_replay rights p) ih
  | subtract pc p _ ih => exact .subtract pc (BlsFp12MulLineStandard.X86_64.weaken_replay rights p) ih
  | nonresidue pc p _ ih => exact .nonresidue pc (BlsFp12MulLineStandard.X86_64.weaken_replay rights p) ih

theorem lift_line {child : Cpu} (pc : child.rip = lineBase start.rip)
    (grant : a = restrict b (BlsFp12MulLineStandard.X86_64.scope child))
    (path : BlsFp12MulLineStandard.X86_64.Path child a s trace t) : Path start b s trace t := by
  subst a
  exact .line pc (widen_line (restriction_subset _ _) path)

#print axioms widen_square
#print axioms lift_square
#print axioms widen_line
#print axioms lift_line

end Crypto.BlsMillerLoop.X86_64
