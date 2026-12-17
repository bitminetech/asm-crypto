import Proofs.KzgFk20.Stable
import Proofs.KzgG1Lincomb.Memory

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000
namespace Crypto.Kzg.Fk20
open Crypto.Baseline (Address Region)
open Crypto.Kzg.G1Fft (cells asVector Canonical Curve pointSlot HasPoint same_point)
open Crypto.Kzg.ExtendedCells (readCells)
open EthLib.Cryptography.Kzg (TrustedSetup cellsOfExtendedEvaluations extendedEvaluations)
open EthLib.Cryptography.Bls (Fr G1)

variable {r : Request} {st : TrustedSetup} {m n t u : Arm64.Memory} {e : Nat} {p : Address}

def Cells (r : Request) (m n : Arm64.Memory) :=
  readCells r.output n = cellsOfExtendedEvaluations (extendedEvaluations (r.coefficients m).toArray)

def Prefix (r : Request) (st : TrustedSetup) (m n : Arm64.Memory) (e : Nat) :=
  ∀ i, i < e → HasPoint n (pointSlot r.points i)
    (if i < 63 then shift st (r.coefficients m) i else G1.zero)

theorem Cells.keep (h : Cells r m n) (v : r.Valid)
    (same : ∀ p, r.output.Contains p → t.cells p = n.cells p) : Cells r m t :=
  (move_output (b := r) v.output same).trans h

theorem Prefix.keep (h : Prefix r st m n e) (v : r.Valid) (he : e ≤ 128)
    (same : ∀ i, i < e → ∀ p, (pointSlot r.points i).Contains p → t.cells p = n.cells p) :
    Prefix r st m t e :=
  fun i hi => (h i hi).move (same_point (a := pointSlot r.points i)
    (v.point (hi.trans_le he)) rfl (same i hi))

theorem Prefix.step (h : Prefix r st m t e)
    (next : HasPoint t (pointSlot r.points e)
      (if e < 63 then shift st (r.coefficients m) e else G1.zero)) :
    Prefix r st m t (e+1) := by
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
  · exact next
  · exact h _ lt

theorem Prefix.linear (h : Prefix r st m t e) (v : r.Valid) (he : e < 63)
    (fixed : Fixed r m n) (input : r.Inputs st m) {code : BitVec 64}
    (result : (r.combination e).Result n t code) : Prefix r st m t (e+1) := by
  have point := (Request.combine_result (fixed.inputs v input).setup he result).2
  rw [fixed.coefficients v] at point
  apply h.step
  rw [if_pos he]
  exact point

theorem Prefix.zero (h : Prefix r st m t e) (he : 63 ≤ e)
    (loaded : Crypto.BlsG1Mul.Standard.RISCV64.InfinityLoaded t (pointSlot r.points e).base) :
    Prefix r st m t (e+1) := by
  apply h.step
  rw [if_neg (Nat.not_lt.mpr he)]
  exact HasPoint.from_value (Crypto.BlsG1Mul.Standard.RISCV64.infinity_point _ _ loaded) (.inl rfl)

theorem Prefix.array (h : Prefix r st m n 128) :
    (asVector 7 (cells r.points n)).toArray = padded st (r.coefficients m) := by
  apply Array.ext
  · rw [Vector.size_toArray,padded_size];rfl
  intro i hi hj
  rw [padded_size] at hj
  simp only [asVector,Vector.getElem_toArray,Vector.getElem_ofFn,padded_read _ _ i hj]
  exact (h i hj).value

theorem Prefix.fft (h : Prefix r st m n 128)
    (roots : RootsOfUnity.Prefix n r.roots.base 128 128)
    (count : n.read64 p = 128#64) : (r.fft p).Inputs n := by
  refine ⟨count,fun i hi => (h i hi).canonical,?_,fun i hi => RootsOfUnity.prefix_canonical roots ⟨i,hi⟩⟩
  intro i hi
  change Crypto.BlsG1Double.onCurve (cells r.points n i)
  rw [cells,(h i hi).value]
  exact (h i hi).curve

structure Ready (r : Request) (st : TrustedSetup) (m u : Arm64.Memory) : Prop where
  valid : Canonical r.points u 128
  answer : Compressed r.points u = proofs (padded st (r.coefficients m))

theorem Prefix.finish (h : Prefix r st m n 128)
    (roots : RootsOfUnity.Prefix n r.roots.base 128 128)
    (fft : (r.fft p).Result n t) (rev : G1Fft.Reversed r.points t u 7) :
    Ready r st m u :=
  ⟨permuted_canonical fft.1 rev,transform h.array (table_values roots) fft.2 rev⟩

def Written (r : Request) (u t : Arm64.Memory) (e : Nat) :=
  ∀ i, i < e → readProof r.out t i = encoded r.points u i

def Retained (r : Request) (u t : Arm64.Memory) :=
  ∀ i, i < 128 → Crypto.BlsG1Double.readPoint t (pointSlot r.points i).base =
    Crypto.BlsG1Double.readPoint u (pointSlot r.points i).base

theorem Retained.keep (h : Retained r u n) (v : r.Valid)
    (same : ∀ p, r.points.Contains p → t.cells p = n.cells p) : Retained r u t :=
  fun i hi => (same_point (a := pointSlot r.points i) (v.point hi) rfl
    (fun p hp => same p (v.point_inside hi p hp))).trans (h i hi)

theorem Written.keep (h : Written r u n e) (v : r.Valid) (he : e ≤ 128)
    (same : ∀ i, i < e → ∀ p, (proofSlot r.out i).Contains p → t.cells p = n.cells p) :
    Written r u t e :=
  fun i hi => (move_proof (r := r) v (hi.trans_le he) (same i hi)).trans (h i hi)

theorem Written.step (h : Written r u t e) (ret : Retained r u n) (he : e < 128)
    (next : (Crypto.BlsFpNeg.ARM64.readWords t (proofSlot r.out e).base).bytes =
      Crypto.BlsG1Compress.reference (Crypto.BlsG1Double.readPoint n (pointSlot r.points e).base)) :
    Written r u t (e+1) := by
  rw [ret e he] at next
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
  · unfold readProof encoded
    rw [next]
  · exact h _ lt

theorem Written.finish (h : Written r u t 128) (ready : Ready r st m u) (output : Cells r m t) :
    r.Result st m t := by
  apply Request.finish output
  rw [← ready.answer]
  exact congrArg Array.ofFn (funext fun i : Crypto.KzgBitReversal.Index 7 => h i.val i.isLt)

#print axioms Prefix.finish
#print axioms Written.finish
end Crypto.Kzg.Fk20
