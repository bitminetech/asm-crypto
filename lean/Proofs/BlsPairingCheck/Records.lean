import Proofs.BlsPairingCheck.Queue

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged Pairs Acc Stack aligned_plus)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Input (l : Layout) (m : Arm64.Memory) (xs : List Pair) : Prop where
  count : xs.length = l.count
  header : m.read64 l.pairs = BitVec.ofNat 64 l.count
  contents : ∀ i (hi : i < xs.length), readPair m (l.current i) = xs[i] ∧ xs[i].Valid

variable {l : Layout} {s : Region} {m n : Arm64.Memory} {i j k : Nat} {a : Word}

variable {xs : List Pair}

theorem keep_word (h : Unchanged m n ⟨a,8⟩) (v : (⟨a,8⟩ : Region).Valid) :
    n.read64 a = m.read64 a := by
  apply read64_eq_of_cells
  intro j
  exact h _ (caller_region_contains_offset _ v j.val j.isLt)

theorem keep_record (h : Unchanged m n ⟨a,432⟩) (v : (⟨a,432⟩ : Region).Valid) :
    readPair n a = readPair m a := by
  have left (k : Nat) (hk : k + 48 ≤ 432) :
      readWords n (a + BitVec.ofNat 64 k) = readWords m (a + BitVec.ofNat 64 k) :=
    words_agree n m (slice_valid ⟨a,432⟩ k 48 v hk (by decide))
      (h.sub (slice_inside ⟨a,432⟩ k 48 v hk (by decide)))
  have right (k : Nat) (hk : k + 96 ≤ 432) :
      readFp2 n (a + BitVec.ofNat 64 k) = readFp2 m (a + BitVec.ofNat 64 k) :=
    fp2_bytes_agree n m (slice_valid ⟨a,432⟩ k 96 v hk (by decide))
      (h.sub (slice_inside ⟨a,432⟩ k 96 v hk (by decide)))
  have l0 := left 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at l0
  simp only [readPair,BlsG1Double.readPoint,BlsG2Double.readPoint,BitVec.add_assoc,
    show 144#64+96#64 = 240#64 by rfl,show 144#64+192#64 = 336#64 by rfl,
    l0,left 48 (by decide),left 96 (by decide),right 144 (by decide),right 240 (by decide),right 336 (by decide)]

theorem Input.keep (d : Input l m xs) (v : Frame l s) (h : Unchanged m n l.input) :
    Input l n xs := by
  refine ⟨d.count,(keep_word (h.sub l.header_in) v.header).trans d.header,?_⟩
  intro i hi
  have bound := hi.trans_eq d.count
  exact ⟨(keep_record (h.sub (v.inside bound)) (v.entry bound)).trans (d.contents i hi).1,
    (d.contents i hi).2⟩

theorem Input.focus {left right : List Pair} {x : Pair} (d : Input l m (left ++ x :: right)) :
    readPair m (l.current left.length) = x ∧ x.Valid := by
  have h := d.contents left.length (by simp)
  simpa using h

theorem Input.unique {ys : List Pair} (d : Input l m xs) (e : Input l m ys) : xs = ys := by
  apply List.ext_getElem (d.count.trans e.count.symm)
  exact fun i hi hj => (d.contents i hi).1.symm.trans (e.contents i hj).1

#print axioms keep_word
#print axioms keep_record
#print axioms Input.keep
#print axioms Input.focus
#print axioms Input.unique

end Crypto.BlsPairingCheck
