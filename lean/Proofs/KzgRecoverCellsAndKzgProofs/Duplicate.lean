import Proofs.KzgRecoverCellsAndKzgProofs.SparseWrite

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

open Pipeline (Block)
open Arena (VectorAt)
open Transfer (Fits Copied)

abbrev firstBuffer (l : Layout) (v : Input) := (area l v .coefficients).base
abbrev workBuffer (l : Layout) (v : Input) := (area l v .values).base

theorem buffers (r : Room l v k) :
    Fits (firstBuffer l v) (workBuffer l v) 262144 :=
  ⟨(usable r.space.valid r.ready .coefficients).valid,
    (usable r.space.valid r.ready .values).valid,
    Arena.separate r.space.valid r.ready (by decide : Area.coefficients ≠ .values),by decide⟩

def coeffBlock (v : Input) : Block := sparse v (full v).size

theorem coeffBlock_eq (v : Input) : (coeffBlock v).toArray = Pipeline.zeroCoeff v := sparseDone v

variable {u : Arm64.Memory} {y : Block}

structure Both (l : Layout) (v : Input) (m : Arm64.Memory) (y : Block) : Prop where
  coeff : VectorAt l v .coefficients m (coeffBlock v)
  extended : VectorAt l v .extended m y

theorem Both.keep (h : Both l v m y) (r : Room l v k) (f : Impact l v k .values m n) :
    Both l v n y :=
  ⟨f.vector r (by decide) rfl h.coeff,f.vector r (by decide) rfl h.extended⟩

theorem duplicate (h : Both l v m y) (r : Room l v k)
    (cp : Copied (firstBuffer l v) (workBuffer l v) 262144 m n) :
    Impact l v k .values m n ∧ Both l v n y ∧ VectorAt l v .values n (coeffBlock v) := by
  have f : Impact l v k .values m n :=
    ⟨fun q _ _ away => cp.frame (buffers r) q away⟩
  refine ⟨f,h.keep r f,?_⟩
  intro i hi
  change i < 8192 at hi
  exact (cp.scalar i (by omega)).trans (h.coeff i hi)

#print axioms buffers
#print axioms coeffBlock_eq
#print axioms Both.keep
#print axioms duplicate
end Crypto.Kzg.RecoverCellsAndKzgProofs.Short
