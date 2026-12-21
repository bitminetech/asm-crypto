import Proofs.KzgRecoverCellsAndKzgProofs.ShortProduct

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Short
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.BatchInverse (slot residue scalar_same load_same)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.Fft (cells)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (CosetEvals)
open Table (Room)
open Arena (area Area Impact usable)
open Pipeline (absent)
open Factor (coeff)

variable {l : Layout} {v : Input} {k : Stack} {a b : Area} {i j : Nat}
  {m n t : Arm64.Memory} {ys : List CosetEvals} {p : Array Fr} {x : Fr}

open Crypto.Kzg.BatchInverse (Outside)

theorem address (l : Layout) (v : Input) (i : Nat) :
    (area l v .short).base + (BitVec.ofNat 64 i <<< 5) = (digit l v i).base := by
  change _ = (area l v .short).base + BitVec.ofNat 64 (32 * i)
  rw [BitVec.ofNat_mul]
  bv_omega

theorem prior (l : Layout) (v : Input) (hi : 0 < i) :
    (digit l v i).base - 32#64 = (digit l v (i-1)).base := by
  rw [← address,← address]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,BitVec.ofNat_add]
  bv_omega

theorem first (l : Layout) (v : Input) :
    (area l v .short).base = (digit l v 0).base := by
  rw [← address]
  simp

structure Launch (l : Layout) (v : Input) (k : Stack) (m n : Arm64.Memory) : Prop where
  room : Room l v k
  link : Outside k.returnSlot m n

theorem Launch.unchanged (h : Launch l v k m n) (a : Area) :
    Unchanged m n (area l v a) :=
  fun q hit => h.link q (fun z => h.room.space.scratch q
    ⟨Stack.link_in h.room.space.room q z,(usable h.room.space.valid h.room.ready a).inside q hit⟩)

theorem Launch.digit (h : Launch l v k m n) (lt : i ≤ 64) :
    value l v n i = value l v m i :=
  scalar_same (valid h.room lt).1 rfl ((h.unchanged .short).sub (valid h.room lt).2)

theorem Launch.scalar (h : Launch l v k m n) (width : (area l v a).bytes = 32) :
    residue n (area l v a).base = residue m (area l v a).base :=
  scalar_same (usable h.room.space.valid h.room.ready a).valid width (h.unchanged a)

theorem Launch.changed (h : Launch l v k m n) (lt : i ≤ 64)
    (write : Outside (Short.digit l v i) n t) : Changed l v k i m t := by
  apply Short.changed h.room lt
  · constructor
    intro q _ link away
    exact (write q (fun hit => away ((valid h.room lt).2 q hit))).trans (h.link q link)
  · intro q hit away
    exact (write q away).trans (h.unchanged .short q hit)

theorem Launch.impact (h : Launch l v k m n) {d : Nat} (bound : d ≤ k.depth)
    (write : ∀ q, ¬(area l v a).Contains q → ¬(Crypto.HMACSHA256.stackRegion k.child d).Contains q →
      t.cells q = n.cells q) : Impact l v k a m t :=
  ⟨fun q free link away => (write q away (free d bound)).trans (h.link q link)⟩

#print axioms address
#print axioms prior
#print axioms first
#print axioms Launch.unchanged
#print axioms Launch.digit
#print axioms Launch.scalar
#print axioms Launch.changed
#print axioms Launch.impact
end Crypto.Kzg.RecoverCellsAndKzgProofs.Short
