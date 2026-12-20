import Proofs.BlsFastAggregateVerifyCached.Upper
import Proofs.BlsAggregateKeys.Operands

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsHashToG2Point (Retained Input)
open Crypto.BlsG1Double (pointValue pointRegion)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlices_disjoint)
open EthLib.Cryptography.Bls.Signatures (DST)
open EthLib.Cryptography.Bls (G1 Fp)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m u n : Arm64.Memory} {keys : KeyTable} {old : Cache} {p : G1 Fp} {i : Nat}

open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.BlsG1AddAffine (inputRegion source)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.BlsG1Double (coordinates onCurve)

structure AddLayout (l : Layout) (k : Stack) (i : Nat) (layout : BlsG1AddAffine.Layout)
    (area : Region) : Prop where
  first : layout.first = k.body
  second : layout.second = (l.table.slot i).base + 56#64
  out : layout.destination = (temporary k).base
  valid : area.Valid
  inputs : ∀ side, (inputRegion layout side).Valid
  output : (pointRegion layout.destination).Valid
  disjoint : ∀ side, (pointRegion layout.destination).Disjoint (inputRegion layout side)
  stackSource : ∀ side, area.Disjoint (inputRegion layout side)
  stackOutput : area.Disjoint (pointRegion layout.destination)
  alignedSource : ∀ side, (source layout side).toNat % 8 = 0
  alignedOutput : layout.destination.toNat % 8 = 0

variable {f : BlsG1AddAffine.Layout} {area : Region} {q : G1 Fp}

theorem Space.add_layout (v : Space l k msg dst) (hi : l.table.reads i)
    (first : f.first = k.body) (second : f.second = (l.table.slot i).base + 56#64)
    (out : f.destination = (temporary k).base)
    {len : Nat} (cap : len ≤ k.depth) (atStack : area = stackRegion k.child len) :
    AddLayout l k i f area := by
  have x : inputRegion f false = pointRegion k.body := by
    change pointRegion f.first = _
    rw [first]
  have y : inputRegion f true = regionSlice (l.table.slot i) 56 96 := by
    change (⟨f.second,96⟩ : Region) = _
    rw [second]
    rfl
  have output : pointRegion f.destination = temporary k := by rw [out];rfl
  have slot := v.valid.table.slot_valid hi.2
  have fits : 56 + 96 ≤ (l.table.slot i).bytes := by change 56 + 96 ≤ 152;decide
  have inside : Within (inputRegion f true) l.table.cache := by
    rw [y]
    exact fun p h => v.valid.table.slot_inside hi.2 p (regionSlice_inside _ _ _ slot fits p h)
  have child : Within area k.full := atStack.symm ▸ Stack.child_in v.room cap
  have away : area.Disjoint k.localFrame := atStack.symm ▸ Stack.child_local v.room cap
  refine ⟨first,second,out,atStack.symm ▸ Stack.child_valid v.room cap,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|_)
    · rw [x];exact v.acc
    · rw [y];exact regionSlice_valid _ _ _ slot fits
  · rw [output];exact v.temp.1
  · rw [output]
    rintro (_|_)
    · rw [x];exact fun p h => v.acc_temp p ⟨h.2,h.1⟩
    · exact fun p h => v.cache p ⟨Stack.local_in v.room p (v.temp.2 p h.1),inside p h.2⟩
  · rintro (_|_)
    · rw [x];exact fun p h => away p ⟨h.1,v.point_in p h.2⟩
    · exact fun p h => v.cache p ⟨child p h.1,inside p h.2⟩
  · rw [output];exact fun p h => away p ⟨h.1,v.temp.2 p h.2⟩
  · rintro (_|_)
    · change f.first.toNat % 8 = 0
      rw [first];exact v.aligned
    · change f.second.toNat % 8 = 0
      rw [second]
      exact aligned_plus (n := 56) ((v.valid.table.single hi).slot_aligned i) (by decide)
  · rw [out];exact aligned_plus (n := 144) v.aligned (by decide)

theorem operands {m : Arm64.Memory} (curve : onCurve p)
    (valid : G1.keyValidatePoint (keys i) = .ok q)
    (acc : pointValue m f.first = coordinates p)
    (x : (BlsFpNeg.ARM64.readWords m f.second).bytes = (BlsG1Uncompress.encodePoint q).x)
    (y : (BlsFpNeg.ARM64.readWords m (f.second + 48)).bytes = (BlsG1Uncompress.encodePoint q).y) :
    BlsAggregateKeys.Operands f m p (keys i) q := by
  refine ⟨curve,valid,acc,?_⟩
  rw [BlsG1AddAffine.readAffine,x,y]
  rfl

#print axioms Space.add_layout
#print axioms operands

end Crypto.BlsFastAggregateVerifyCached
