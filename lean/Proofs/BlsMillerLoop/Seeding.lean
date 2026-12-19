import Proofs.BlsMillerLoop.Stack

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open Crypto.BlsMiller (Copied)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp12Frobenius (onePair)
open Crypto.BlsFp12Mul (values)

/-- The input portion is read-only, even in records whose initial T is still arbitrary. -/
structure Seeded (b : Buffers) (xs : List Pair) (m : Arm64.Memory) (k : Nat) : Prop where
  entry : AtEntry b m xs
  bound : k ≤ b.count
  ready : ∀ i (hi : i < xs.length), i < k → Stored m (b.row i) (init xs[i])

variable {b : Buffers} {xs : List Pair} {m n : Arm64.Memory} {k : Nat}

theorem AtEntry.begin_seed (h : AtEntry b m xs) : Seeded b xs m 0 :=
  ⟨h,Nat.zero_le _,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Seeded.keep (h : Seeded b xs m k) (v : b.Valid)
    (frame : Unchanged m n b.entries) : Seeded b xs n k := by
  have rows (i : Nat) (hi : i < b.count) : Unchanged m n (record (b.row i)) :=
    frame.sub fun _ => row_inside v.entries hi
  refine ⟨⟨h.entry.count,h.entry.pairs.keep ?_ ?_⟩,h.bound,?_⟩
  · rw [h.entry.count];exact v.entries
  · intro i hi
    exact (rows i (hi.trans_eq h.entry.count)).sub fun _ => source_inside
  · intro i hi earlier
    have j := hi.trans_eq h.entry.count
    exact (h.ready i hi earlier).keep (v.record_at j) (rows i j)

theorem Seeded.next (h : Seeded b xs m k) (v : b.Valid) (idx : k < b.count)
    (xy : Copied m n (b.row k) (b.row k+288#64) 24)
    (z : (readFp2 n (b.row k+480#64)).values = onePair)
    (frame : OutsideRow m n b.pairs b.count k) : Seeded b xs n (k+1) := by
  have same := frame.same v.entries idx
  have here : Seed m n (b.row k) :=
    ⟨same.pair (source_valid (v.record_at idx)),xy,z⟩
  refine ⟨⟨h.entry.count,h.entry.pairs.keep ?_ ?_⟩,idx,?_⟩
  · rw [h.entry.count];exact v.entries
  · intro i hi
    by_cases eq : k = i
    · subst i;exact same
    · exact (frame.other v.entries idx (hi.trans_eq h.entry.count) eq).sub fun _ => source_inside
  · intro i hi le
    by_cases eq : k = i
    · subst i
      obtain ⟨pair,valid⟩ := h.entry.pairs k hi
      rw [← pair]
      exact here.stored (pair.symm ▸ valid)
    · have j := hi.trans_eq h.entry.count
      exact (h.ready i hi (by omega)).keep (v.record_at j) (frame.other v.entries idx j eq)

theorem Seeded.done (h : Seeded b xs m b.count)
    (one : values m b.f = BlsFp12CyclotomicPow.oneValue) : Holds b m (start xs) := by
  refine ⟨(List.length_map init).trans h.entry.count,?_,Acc.one one⟩
  intro i hi
  change i < (xs.map init).length at hi
  have bound : i < xs.length := by simpa only [List.length_map] using hi
  change Stored m (b.row i) (xs.map init)[i]
  rw [List.getElem_map]
  exact h.ready i bound (bound.trans_eq h.entry.count)

theorem written.readonly {stack : Crypto.Baseline.Region} (frame : Frame b stack) (hk : k < b.count)
    {p : Crypto.Poly1305.Word} (hit : (source (b.row k)).Contains p) :
    ¬written b stack p := by
  have row := source_inside hit
  have entries := row_inside frame.buffers.entries hk row
  rintro (x|x|x|⟨i,hi,x⟩)
  · exact frame.buffers.outputEntries p ⟨x,entries⟩
  · exact frame.buffers.entriesScratch p ⟨entries,x⟩
  · exact frame.entries p ⟨x,entries⟩
  · by_cases eq : i = k
    · subst i;exact apart (frame.buffers.record_at hk) p ⟨hit,x⟩
    · exact rows_disjoint frame.buffers.entries hi hk eq p
        ⟨target_inside (frame.buffers.record_at hi) x,row⟩

#print axioms AtEntry.begin_seed
#print axioms Seeded.keep
#print axioms Seeded.next
#print axioms Seeded.done
#print axioms written.readonly

end Crypto.BlsMillerLoop
