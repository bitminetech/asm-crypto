import Proofs.KzgVerifyCellKzgProofBatch.InterpolationRows

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator

open EthLib.Cryptography.Bls (Fr)
open Crypto.BlsMillerLoop (Stack Unchanged)
open FrInverse (encodeValue)
open BatchInverse (residue scalar_same)

def Stored (l : Layout) (v : Input) (sum : Array Fr) (m : Arm64.Memory) :=
  ∀ i (hi : i < sum.size), residue m (cell l v i).base = encodeValue sum[i]

structure Inner (l : Layout) (v : Input) (sum coeff : Array Fr) (p : Fr)
    (j : Nat) (m : Arm64.Memory) : Prop where
  width : sum.size = 64
  count : coeff.size = 64
  bound : j ≤ 64
  written : ∀ i (hi : i < 64), i < j → residue m (cell l v i).base =
    encodeValue ((sum[i]'(hi.trans_eq width.symm)) + (coeff[i]'(hi.trans_eq count.symm)) * p)
  pending : ∀ i (hi : i < 64), j ≤ i → residue m (cell l v i).base =
    encodeValue (sum[i]'(hi.trans_eq width.symm))

variable {l : Layout} {v : Input} {sum coeff : Array Fr} {p : Fr} {i j : Nat}
  {m t : Arm64.Memory} {k : Stack}

theorem init (l : Layout) (v : Input) (m : Arm64.Memory)
    (h : ∀ i < 64, residue m (cell l v i).base = encodeValue (0 : Fr)) :
    Stored l v (Array.replicate 64 Fr.zero) m := by
  intro i hi
  rw [Array.getElem_replicate]
  exact h i (by simpa using hi)

theorem Stored.keep (h : Stored l v sum m) (width : sum.size = 64)
    (r : Table.Room l v k) (frame : Unchanged m t (area l v)) : Stored l v sum t := by
  intro i hi
  have bounds := location r (hi.trans_eq width)
  exact (scalar_same bounds.1 rfl (fun q hit => frame q (bounds.2 q hit))).trans (h i hi)

theorem Stored.start (h : Stored l v sum m) (a : sum.size = 64) (b : coeff.size = 64)
    (p : Fr) : Inner l v sum coeff p 0 m :=
  ⟨a,b,by decide,fun _ _ lt => (Nat.not_lt_zero _ lt).elim,fun i hi _ => h i (hi.trans_eq a.symm)⟩

theorem Inner.advance (h : Inner l v sum coeff p j m) (r : Table.Room l v k)
    (lt : j < 64) (written : residue t (cell l v j).base =
      encodeValue ((sum[j]'(lt.trans_eq h.width.symm)) + (coeff[j]'(lt.trans_eq h.count.symm)) * p))
    (frame : ∀ i < 64, i ≠ j → Unchanged m t (cell l v i)) :
    Inner l v sum coeff p (j+1) t := by
  refine ⟨h.width,h.count,lt,?_,?_⟩
  · intro i hi done
    by_cases eq : i = j
    · subst i; exact written
    exact (scalar_same (location r hi).1 rfl (frame i hi eq)).trans (h.written i hi (by omega))
  · intro i hi le
    exact (scalar_same (location r hi).1 rfl (frame i hi (by omega))).trans (h.pending i hi (by omega))

theorem Inner.complete (h : Inner l v sum coeff p 64 m) :
    Stored l v (accumulate sum coeff p) m := by
  intro i hi
  have lt : i < 64 := by simpa [accumulate,h.width,h.count] using hi
  simp only [accumulate,Array.getElem_zipWith]
  exact h.written i lt lt

#print axioms init
#print axioms Stored.keep
#print axioms Stored.start
#print axioms Inner.advance
#print axioms Inner.complete
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
