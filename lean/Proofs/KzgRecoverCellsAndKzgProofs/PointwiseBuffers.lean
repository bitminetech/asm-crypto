import Proofs.KzgRecoverCellsAndKzgProofs.PointwiseWrite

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

variable {b : Stage}

def Stage.left : Stage → Area
  | .times => .values
  | .quotient => .extended

def Stage.right : Stage → Area
  | .times => .extended
  | .quotient => .reciprocals

theorem address (l : Layout) (v : Input) (a : Area) (i : Nat) :
    (area l v a).base + (BitVec.ofNat 64 i <<< 5) = (slot (area l v a) i).base := by
  change _ = (area l v a).base + BitVec.ofNat 64 (32 * i)
  rw [BitVec.ofNat_mul]
  bv_omega

structure Buffers (l : Layout) (v : Input) (ys : Array CosetEvals) (b : Stage)
    (i : Nat) (m : Arm64.Memory) : Prop where
  current : VectorAt l v .extended m (progress v ys b i)
  side : VectorAt l v b.side m (auxiliary v ys b)
  saved : b = .times → VectorAt l v .coefficients m (Short.coeffBlock v)

theorem Buffers.keep (h : Buffers l v ys b i m) (r : Room l v k)
    (same : ∀ a, Unchanged m n (area l v a)) : Buffers l v ys b i n :=
  ⟨h.current.keep r rfl (same _),h.side.keep r (by cases b <;> rfl) (same _),
    fun e => (h.saved e).keep r rfl (same _)⟩

theorem Buffers.factors (h : Buffers l v ys b i m) (hi : i < 8192) :
    ∃ x y : Fr, residue m (slot (area l v b.left) i).base = encodeValue x ∧
      residue m (slot (area l v b.right) i).base = encodeValue y ∧ x * y = term v ys b i hi := by
  have old := h.current i hi
  rw [get _ _ _ _ hi,if_neg (Nat.lt_irrefl _)] at old
  have side := h.side i hi
  cases b
  · exact ⟨_,_,side,old,rfl⟩
  · exact ⟨_,_,old,side,rfl⟩

theorem Buffers.scratch {rv : Bool} (h : Buffers l v ys b i m) (r : Room l v k)
    (f : Impact l v k (Short.temp rv) m n) : Buffers l v ys b i n := by
  refine ⟨f.vector r ?_ rfl h.current,f.vector r ?_ (by cases b <;> rfl) h.side,
    fun e => f.vector r ?_ rfl (h.saved e)⟩
  · cases rv <;> intro eq <;> cases eq
  · cases b <;> cases rv <;> intro eq <;> cases eq
  · cases rv <;> intro eq <;> cases eq

theorem Buffers.next {rv : Bool} (h : Buffers l v ys b i m) (r : Room l v k) (hi : i < 8192)
    (value : residue m (area l v (Short.temp rv)).base = encodeValue (term v ys b i hi))
    (copy : Copied (area l v (Short.temp rv)).base (target l v i).base 32 m n) :
    Impact l v k .extended m n ∧ Buffers l v ys b (i+1) n := by
  obtain ⟨f,cur⟩ := write r hi value h.current copy
  exact ⟨f,cur,f.vector r (by cases b <;> intro e <;> cases e) (by cases b <;> rfl) h.side,
    fun e => f.vector r (by decide) rfl (h.saved e)⟩

#print axioms address
#print axioms Buffers.keep
#print axioms Buffers.factors
#print axioms Buffers.scratch
#print axioms Buffers.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.Pointwise
