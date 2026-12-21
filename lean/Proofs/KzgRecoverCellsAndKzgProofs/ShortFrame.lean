import Proofs.KzgRecoverCellsAndKzgProofs.ShortRoots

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

def temp (rv : Bool) := if rv then Area.rvTemporary else Area.temporary

theorem temp_width (l : Layout) (v : Input) (rv : Bool) :
    (area l v (temp rv)).bytes = 32 := by cases rv <;> rfl

theorem temp_base (l : Layout) (v : Input) (rv : Bool) :
    (area l v (temp rv)).base = l.work + 8#64 + (if rv then 1582144#64 else 1582112#64) := by
  rw [Arena.base]
  cases rv <;> rfl

def digit (l : Layout) (v : Input) (i : Nat) := slot (area l v .short) i

theorem valid (r : Room l v k) (lt : i ≤ 64) :
    (digit l v i).Valid ∧ Within (digit l v i) (area l v .short) := by
  have ok := (usable r.space.valid r.ready .short).valid
  have bound : 32 * i + 32 ≤ (area l v .short).bytes := by change _ ≤ 2080; omega
  exact ⟨regionSlice_valid _ _ _ ok bound,regionSlice_inside _ _ _ ok bound⟩

theorem separate (r : Room l v k) (left : i ≤ 64) (right : j ≤ 64) (ne : i ≠ j) :
    (digit l v i).Disjoint (digit l v j) := by
  have ok : (area l v .short).Valid := (usable r.space.valid r.ready .short).valid
  have width : (area l v .short).bytes = 2080 := rfl
  rcases Nat.lt_or_gt_of_ne ne with lo | hi
  · exact regionSlices_disjoint _ _ _ _ _ ok (by omega) (by omega)
  · have h := regionSlices_disjoint _ (32 * j) 32 (32 * i) 32 ok (by omega) (by omega)
    exact fun q hit => h q hit.symm

def value (l : Layout) (v : Input) (m : Arm64.Memory) (i : Nat) :=
  residue m (digit l v i).base

def Changed (l : Layout) (v : Input) (k : Stack) (i : Nat) (m n : Arm64.Memory) :=
  Impact l v k .short m n ∧
  ∀ j ≤ 64, i ≠ j → value l v n j = value l v m j

theorem changed (r : Room l v k) (lt : i ≤ 64)
    (frame : Impact l v k .short m n)
    (other : ∀ q, (area l v .short).Contains q → ¬(digit l v i).Contains q → n.cells q = m.cells q) :
    Changed l v k i m n := by
  refine ⟨frame,?_⟩
  intro j bound ne
  exact scalar_same (valid r bound).1 rfl (fun q hit =>
    other q ((valid r bound).2 q hit) (fun z => separate r lt bound ne q ⟨z,hit⟩))

theorem stable (r : Room l v k) (f : Impact l v k a m n)
    (ne : a ≠ .short) (lt : i ≤ 64) : value l v n i = value l v m i :=
  scalar_same (valid r lt).1 rfl ((f.other r ne).sub (valid r lt).2)

theorem scalar (r : Room l v k) (f : Impact l v k a m n) (ne : a ≠ b)
    (width : (area l v b).bytes = 32) :
    residue n (area l v b).base = residue m (area l v b).base :=
  scalar_same (usable r.space.valid r.ready b).valid width (f.other r ne)

theorem gaps (r : Room l v k) (f : Impact l v k a m n) (ne : a ≠ .missing)
    (h : Gap.Stores l v (absent v) m) : Gap.Stores l v (absent v) n := by
  intro i lt
  have le := absent_size r.ready
  have fit : 8 * i + 8 ≤ (area l v .missing).bytes := by change _ ≤ 1024; omega
  exact (load_same _ (usable r.space.valid r.ready .missing).valid _ fit (f.other r ne)).trans (h i lt)

#print axioms temp_width
#print axioms temp_base
#print axioms valid
#print axioms separate
#print axioms changed
#print axioms stable
#print axioms scalar
#print axioms gaps
end Crypto.Kzg.RecoverCellsAndKzgProofs.Short
