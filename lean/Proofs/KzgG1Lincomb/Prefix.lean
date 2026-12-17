import Proofs.KzgG1Lincomb.Degree
import Proofs.BlsG1Mul.Infinity

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
namespace Crypto.Kzg.G1Lincomb
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Cryptography.Kzg (g1LincombPoints)

variable {n w : Nat}
open Crypto.BlsG1Double (onCurve)
open Crypto.BlsG1Add (add_on_curve)
open EthLib.Cryptography (FieldOps)
open scoped EthLib.Cryptography.Bls.Fp

variable {α : Type} {j : Nat}

def foldFirst (f : α → Fin n → α) (a : α) (j : Nat) :=
  ((List.finRange n).take j).foldl f a

@[simp] theorem foldFirst_zero (f : α → Fin n → α) (a : α) : foldFirst f a 0 = a := rfl

theorem foldFirst_step (f : α → Fin n → α) (a : α) (h : j < n) :
    foldFirst f a (j+1) = f (foldFirst f a j) ⟨j,h⟩ := by
  unfold foldFirst
  rw [List.take_add_one,List.getElem?_eq_getElem (show j < (List.finRange n).length by simpa using h)]
  simp

theorem foldFirst_full (f : α → Fin n → α) (a : α) :
    foldFirst f a n = (List.finRange n).foldl f a := by
  unfold foldFirst
  rw [List.take_of_length_le (by simp)]

theorem self_add (p : Point) : p.add p = p.double := by
  rw [G1.add]
  by_cases hz : FieldOps.isZero p.z = true
  · rw [if_pos hz,G1.double,if_pos hz]
  rw [if_neg hz,if_neg hz]
  split
  · rename_i one
    have z : p.z = 1 := Fp.beq_iff.mp one
    simp [G1.addMixed,z,Fp.beq_iff]
  · simp [G1.addGeneral,Fp.beq_iff]

abbrev Buckets := Vector Point 256
def empty : Buckets := Vector.replicate 256 G1.zero
def put (bs : Buckets) (p : Point) (d : Fin 256) :=
  if d.val ≠ 0 then bs.set d.val ((bs[d.val]).add p) else bs

def byte (x : Vector Fr n) (k : Nat) (j : Fin n) : Fin 256 :=
  ⟨G1.windowVal x[j.val].val k,G1.windowVal_lt _ _⟩

def placed (p : Vector Point n) (x : Vector Fr n) (k : Nat) :=
  foldFirst (fun bs j => put bs p[j.val] (byte x k j)) empty

def sweep (bs : Buckets) :=
  foldFirst (fun (rp : MProd Point Point) (i : Fin 255) =>
    let running := G1.add rp.2 bs[255-i.val]
    ⟨G1.add rp.1 running,running⟩) ⟨G1.zero,G1.zero⟩

theorem placed_full (p : Vector Point n) (x : Vector Fr n) (k : Fin w) :
    placed p x k.val n = G1.msmBuckets p ((values x).map (G1.msmDigits w)) k := by
  rw [placed,foldFirst_full]
  simp [G1.msmBuckets,values,G1.msmDigits,empty,put,byte]

theorem sweep_full (bs : Buckets) : sweep bs 255 = G1.msmRunning bs := by
  rw [sweep,foldFirst_full]
  rfl

theorem window_sum (p : Vector Point n) (x : Vector Fr n) (t : Fin w) :
    (sweep (placed p x (w-1-t.val) n) 255).1 = sum p x t := by
  rw [sweep_full,show w-1-t.val = t.rev.val by simp [Fin.rev];omega,placed_full]
  rfl

#print axioms window_sum
#print axioms self_add
end Crypto.Kzg.G1Lincomb
