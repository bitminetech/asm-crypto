import Proofs.KzgRecoverCellsAndKzgProofs.Transforms

set_option autoImplicit false
set_option maxHeartbeats 450000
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

inductive Stage where
  | times | quotient

def Stage.side : Stage → Area
  | .times => .values
  | .quotient => .reciprocals

def Stage.next : Stage → Transforms.Step
  | .times => .numerator
  | .quotient => .restore

def initial (v : Input) (ys : Array CosetEvals) : Stage → Block
  | .times => Arena.permuted v ys
  | .quotient => Transforms.output v ys .shift

def auxiliary (v : Input) (ys : Array CosetEvals) : Stage → Block
  | .times => Transforms.output v ys .forward
  | .quotient => ⟨Pipeline.inverse v,Pipeline.inverseSize v⟩

def final (v : Input) (ys : Array CosetEvals) (b : Stage) :=
  Transforms.input v ys b.next

def combine (b : Stage) (x y : Fr) : Fr :=
  match b with
  | .times => y * x
  | .quotient => x * y

variable {b : Stage}

private theorem swap (p q : Array Fr) :
    Array.zipWith (· * ·) p q = Array.zipWith (combine .times) q p := by
  apply Array.ext
  · simp only [Array.size_zipWith,Nat.min_comm]
  intro i hi hj
  rw [Array.getElem_zipWith,Array.getElem_zipWith]
  rfl

attribute [local irreducible] Pipeline.zeroEval Arena.permuted Pipeline.extended Pipeline.shifted Pipeline.inverse

theorem zipped (v : Input) (ys : Array CosetEvals) (b : Stage) :
    (final v ys b).toArray =
      Array.zipWith (combine b) (initial v ys b).toArray (auxiliary v ys b).toArray := by
  cases b <;> simp only [final,Stage.next,Transforms.input,initial,auxiliary,Transforms.output,
    Pipeline.times,Pipeline.quotient,Arena.permuted_eq]
  · exact swap _ _
  · rfl

private theorem getZip {n : Nat} (f : Fr → Fr → Fr) (r p q : Vector Fr n)
    (eq : r.toArray = Array.zipWith f p.toArray q.toArray) (hi : i < n) :
    r[i] = f p[i] q[i] := by
  have h : i < r.toArray.size := by simpa using hi
  have out := congrArg (fun x : Array Fr => x[i]?) eq
  have h' : i < (Array.zipWith f p.toArray q.toArray).size := by rw [← eq];exact h
  dsimp only at out
  rw [Array.getElem?_eq_getElem h,Array.getElem?_eq_getElem h',
    Array.getElem_zipWith] at out
  exact Option.some.inj out

theorem product (v : Input) (ys : Array CosetEvals) (b : Stage) (hi : i < 8192) :
    (final v ys b)[i] = combine b (initial v ys b)[i] (auxiliary v ys b)[i] :=
  getZip _ _ _ _ (zipped v ys b) hi

def progress (v : Input) (ys : Array CosetEvals) (b : Stage) (i : Nat) : Block :=
  Vector.ofFn fun j => if j.val < i then (final v ys b)[j.val] else (initial v ys b)[j.val]

private theorem element {n j : Nat} (f : Fin n → Fr) (h : j < n) :
    (Vector.ofFn f)[j] = f ⟨j,h⟩ := by simp

theorem get (v : Input) (ys : Array CosetEvals) (b : Stage) (i : Nat) (hj : j < 8192) :
    (progress v ys b i)[j] = if j < i then (final v ys b)[j] else (initial v ys b)[j] :=
  element _ hj

theorem first (v : Input) (ys : Array CosetEvals) (b : Stage) :
    progress v ys b 0 = initial v ys b := by
  ext j h
  rw [get _ _ _ _ h,if_neg (Nat.not_lt_zero _)]

theorem last (v : Input) (ys : Array CosetEvals) (b : Stage) :
    progress v ys b 8192 = final v ys b := by
  ext j h
  change j < 8192 at h
  rw [get _ _ _ _ h,if_pos h]

theorem advance (v : Input) (ys : Array CosetEvals) (b : Stage) (i : Nat) (hj : j < 8192) :
    (progress v ys b (i+1))[j] = if j = i then
      combine b (initial v ys b)[j] (auxiliary v ys b)[j] else (progress v ys b i)[j] := by
  rw [get _ _ _ _ hj,get _ _ _ _ hj,← product v ys b hj]
  by_cases e : j = i
  · rw [if_pos e,if_pos (by omega : j < i+1)]
  · rw [if_neg e]
    by_cases lt : j < i
    · rw [if_pos lt,if_pos (by omega : j < i+1)]
    · rw [if_neg lt,if_neg (by omega : ¬ j < i+1)]

#print axioms zipped
#print axioms product
#print axioms get
#print axioms first
#print axioms last
#print axioms advance
end Crypto.Kzg.RecoverCellsAndKzgProofs.Pointwise
