import Proofs.BlsAggregate.Preservation

namespace Crypto.BlsAggregate.Stack
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice regionSlice_subset)

variable {f : Stack}

theorem Good.localStack (g : f.Good) (n : Nat) (fits : n ≤ f.child) :
    ∀ x, (stackRegion f.low n).Contains x → f.callee.Contains x := by
  have eq : f.part (f.child - n) n = stackRegion f.low n := by
    unfold part area
    rw [stackRegion_slice _ _ _ _ (by unfold bytes;omega)]
    unfold stackRegion low bytes
    rw [show f.caller + f.child - (f.child - n) = f.caller + n by omega,
      BitVec.ofNat_add,BitVec.sub_sub]
  rw [← eq]
  exact g.subset _ _ 0 _ (by omega) (by omega) (by unfold bytes;omega)

theorem Good.pushStack (g : f.Good) (n : Nat) (fits : n+8 ≤ f.child) :
    ∀ x, (stackRegion (f.low - 8#64) n).Contains x → f.callee.Contains x := by
  have eq : f.part (f.child - (n+8)) n = stackRegion (f.low - 8#64) n := by
    unfold part area
    rw [stackRegion_slice _ _ _ _ (by unfold bytes;omega)]
    unfold stackRegion low bytes
    rw [show f.caller + f.child - (f.child - (n+8)) = f.caller + 8 + n by omega,
      BitVec.ofNat_add,BitVec.ofNat_add,BitVec.sub_sub,BitVec.sub_sub,BitVec.add_assoc]
  rw [← eq]
  exact g.subset _ _ 0 _ (by omega) (by omega) (by unfold bytes;omega)

theorem Good.child_valid (g : f.Good) : f.callee.Valid :=
  g.extent 0 f.child (by unfold bytes;omega)

theorem Good.child_inside (g : f.Good) : ∀ p, f.callee.Contains p → f.area.Contains p :=
  g.inside 0 f.child (by unfold bytes;omega)

theorem Good.child_room (g : f.Good) : f.child ≤ f.low.toNat := by
  have h := g.room
  unfold bytes at h
  unfold low
  have lim := f.top.isLt
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 f.caller).toNat ≤ f.top.toNat;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

#print axioms Good.localStack
#print axioms Good.pushStack
#print axioms Good.child_valid
#print axioms Good.child_inside
#print axioms Good.child_room

end Crypto.BlsAggregate.Stack
