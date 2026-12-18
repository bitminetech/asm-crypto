import Proofs.BlsFp2Mul.ScalarMemory
import Proofs.BlsG2Double.MemoryPlan
import Proofs.BlsAggregate.Stack
import Proofs.BlsAggregate.SignatureList

namespace Crypto.BlsAggregate
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open Crypto.Baseline (Address Region)
open Crypto.BlsFp2Mul (fieldRegion)
open Crypto.BlsG2Double (pointRegion)

structure Placement (f : Stack) (h : Header) (out one : Region) : Prop where
  good : f.Good
  input : h.Valid
  dest : out.Valid
  outputSize : out.bytes = 96
  outputAligned : out.base.toNat % 8 = 0
  pool : one.Valid
  poolSize : one.bytes = 48
  poolAligned : one.base.toNat % 8 = 0
  listStack : h.region.Disjoint f.area
  listOut : h.region.Disjoint out
  outStack : out.Disjoint f.area
  poolStack : one.Disjoint f.area
  poolOut : one.Disjoint out

variable {f : Stack} {h : Header} {out one : Region}

theorem Stack.Good.window (g : f.Good) (i n : Nat) (fit : i+n ≤ 864) :
    (⟨f.low + BitVec.ofNat 64 i,n⟩ : Region).Valid ∧
    ∀ p, (⟨f.low + BitVec.ofNat 64 i,n⟩ : Region).Contains p → f.workspace.Contains p := by
  rw [← Stack.base]
  have := g.fits
  exact ⟨g.extent _ _ (by unfold Stack.bytes;omega),g.subset _ _ _ _ (by omega) (by omega)
    g.workspace_fits⟩

theorem Placement.window (v : Placement f h out one) (i n : Nat) (fit : i+n ≤ 864) :
    (⟨f.low + BitVec.ofNat 64 i,n⟩ : Region).Valid ∧
    (⟨f.low + BitVec.ofNat 64 i,n⟩ : Region).Disjoint (fieldRegion one.base) := by
  obtain ⟨valid,inside⟩ := v.good.window i n fit
  have eq : fieldRegion one.base = one := by unfold fieldRegion; rw [← v.poolSize]
  rw [eq]
  exact ⟨valid,fun p hit => v.poolStack p ⟨hit.2,
    v.good.inside _ _ v.good.workspace_fits p (inside _ hit.1)⟩⟩

theorem Placement.poolValid (v : Placement f h out one) : (fieldRegion one.base).Valid := by
  unfold fieldRegion;rw [← v.poolSize];exact v.pool

theorem Placement.acc (v : Placement f h out one) :
    (pointRegion f.low).Valid ∧ (pointRegion f.low).Disjoint (fieldRegion one.base) := by
  simpa [pointRegion] using v.window 0 288 (by decide)

#print axioms Stack.Good.window
#print axioms Placement.window
#print axioms Placement.poolValid
#print axioms Placement.acc

end Crypto.BlsAggregate
