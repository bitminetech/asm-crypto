import Proofs.KzgRecoverCellsAndKzgProofs.Pointwise

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 34000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Pointwise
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
open Pipeline (Block)
open Arena (VectorAt)
open Transfer (Fits Copied)

variable {l : Layout} {v : Input} {k : Stack} {a : Area} {i j : Nat}
  {m n t : Arm64.Memory} {ys : Array CosetEvals}

open Short (temp copiedScalar)
variable {rv : Bool} {b : Stage}

def target (l : Layout) (v : Input) (i : Nat) := slot (area l v .extended) i

theorem destination (r : Room l v k) (hi : i < 8192) :
    (target l v i).Valid ∧ Within (target l v i) (area l v .extended) := by
  have ok : (area l v .extended).Valid := (usable r.space.valid r.ready .extended).valid
  have bound : 32 * i + 32 ≤ (area l v .extended).bytes := by change _ ≤ 262144;omega
  exact ⟨regionSlice_valid _ _ _ ok bound,regionSlice_inside _ _ _ ok bound⟩

theorem fits (r : Room l v k) (hi : i < 8192) (rv : Bool) :
    Fits (area l v (temp rv)).base (target l v i).base 32 := by
  obtain ⟨dst,right⟩ := destination r hi
  have diff := Arena.separate r.space.valid r.ready
    (show temp rv ≠ .extended by cases rv <;> intro e <;> cases e)
  have valid := (usable r.space.valid r.ready (temp rv)).valid
  cases rv <;> exact ⟨valid,dst,fun q h => diff q ⟨h.1,right q h.2⟩,by decide⟩

theorem away (r : Room l v k) (hi : i < 8192) (lt : j < 8192) (miss : j ≠ i) :
    (target l v i).Disjoint (slot (area l v .extended) j) := by
  have ok : (area l v .extended).Valid := (usable r.space.valid r.ready .extended).valid
  have size : (area l v .extended).bytes = 262144 := rfl
  by_cases lo : j < i
  · have h := regionSlices_disjoint _ (32*j) 32 (32 * i) 32 ok (by omega) (by omega)
    exact fun q hit => h q hit.symm
  · exact regionSlices_disjoint _ _ _ _ _ ok (by omega) (by omega)

def term (v : Input) (ys : Array CosetEvals) (b : Stage) (i : Nat) (hi : i < 8192) :=
  combine b (initial v ys b)[i] (auxiliary v ys b)[i]

theorem write (r : Room l v k) (hi : i < 8192)
    (value : residue m (area l v (temp rv)).base = encodeValue (term v ys b i hi))
    (prev : VectorAt l v .extended m (progress v ys b i))
    (copy : Copied (area l v (temp rv)).base (target l v i).base 32 m n) :
    Impact l v k .extended m n ∧ VectorAt l v .extended n (progress v ys b (i+1)) := by
  have out : Crypto.Kzg.BatchInverse.Outside (target l v i) m n := copy.frame (fits r hi rv)
  refine ⟨⟨fun q _ _ miss => out q (fun z => miss ((destination r hi).2 q z))⟩,?_⟩
  intro j hj
  change j < 8192 at hj
  rw [advance v ys b i hj]
  by_cases eq : j = i
  · subst j
    rw [if_pos rfl]
    exact (copiedScalar copy).trans value
  · rw [if_neg eq,← prev j hj]
    have ok : (area l v .extended).Valid := (usable r.space.valid r.ready .extended).valid
    have bound : 32*j + 32 ≤ (area l v .extended).bytes := by change _ ≤ 262144; omega
    exact out.other (regionSlice_valid _ _ _ ok bound) rfl (away r hi hj eq)

#print axioms destination
#print axioms fits
#print axioms away
#print axioms write
end Crypto.Kzg.RecoverCellsAndKzgProofs.Pointwise
