import Proofs.BlsAggregateKeys.Memory
import Proofs.BlsAggregateKeys.Stack
import Proofs.BlsAggregateKeys.KeyList

namespace Crypto.BlsAggregateKeys
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open Crypto.Baseline (Address Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside copiedRegion copyWords copied_outside)
open Crypto.BlsFp2Mul (fieldValue fieldRegion read_field_agree)
open Crypto.BlsG1Double (pointRegion)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

structure Placement (f : Stack) (h : Header) (out one : Region) : Prop where
  good : f.Good
  input : h.Valid
  dest : out.Valid
  outputSize : out.bytes = 144
  outputAligned : out.base.toNat % 8 = 0
  pool : one.Valid
  poolSize : one.bytes = 48
  poolAligned : one.base.toNat % 8 = 0
  keysStack : h.region.Disjoint f.area
  keysOut : h.region.Disjoint out
  outStack : out.Disjoint f.area
  poolStack : one.Disjoint f.area
  poolOut : one.Disjoint out

variable {f : Stack} {h : Header} {out one : Region}

theorem Stack.Good.window (g : f.Good) (i n : Nat) (fit : i+n ≤ 384) :
    (⟨f.low + BitVec.ofNat 64 i,n⟩ : Region).Valid ∧
    ∀ p, (⟨f.low + BitVec.ofNat 64 i,n⟩ : Region).Contains p → f.workspace.Contains p := by
  rw [← Stack.base]
  have := g.fits
  exact ⟨g.extent _ _ (by unfold Stack.bytes;omega),g.subset _ _ _ _ (by omega) (by omega)
    g.workspace_fits⟩

theorem Placement.window (v : Placement f h out one) (i n : Nat) (fit : i+n ≤ 384) :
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
  simpa [pointRegion] using v.window 0 144 (by decide)

theorem install_outside (m : Arm64.Memory) (p one : Address) (v : (pointRegion p).Valid)
    (a : Address) (away : ¬(pointRegion p).Contains a) :
    (install m p one).cells a = m.cells a := by
  let x := copyWords m p one 6
  let y := copyWords x (p+48#64) one 6
  have xv : (copiedRegion p 6).Valid := by
    simpa [copiedRegion,slice,pointRegion] using
      slice_valid _ 0 48 v (by change _ ≤ 144;decide) (by decide)
  have yv := slice_valid _ 48 48 v (by change _ ≤ 144;decide) (by decide)
  have zv := slice_valid _ 96 48 v (by change _ ≤ 144;decide) (by decide)
  have outside (i : Nat) (fit : i+48 ≤ 144) :
      ¬(slice (pointRegion p) i 48).Contains a :=
    fun hit => away (slice_inside _ i 48 v fit (by decide) _ hit)
  have ax : ¬(copiedRegion p 6).Contains a := by
    simpa [copiedRegion,slice,pointRegion] using outside 0 (by decide)
  have az : ¬(copiedRegion (p+96#64) 6).Contains a := outside 96 (by decide)
  have ay : ¬(copiedRegion (p+48#64) 6).Contains a := outside 48 (by decide)
  have yvalid : (copiedRegion (p+48#64) 6).Valid := yv
  have zvalid : (copiedRegion (p+96#64) 6).Valid := zv
  have z : (install m p one).cells a = y.cells a := by
    unfold install
    rw [writeWords_outside _ (p+96#64) _ 6 a (caller_outside_delta _ zvalid a az)]
  have mid : y.cells a = x.cells a := copied_outside x (p+48#64) one 6 yvalid a ay
  exact z.trans (mid.trans (copied_outside m p one 6 xv a ax))

end Crypto.BlsAggregateKeys
