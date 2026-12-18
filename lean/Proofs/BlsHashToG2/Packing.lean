import Proofs.BlsHashToG2.Area

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsHashToG2

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.BlsHashToG2Point (savedAt Retained)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6MulV (representative)
open Crypto.BlsG2Neg (Point)
open Crypto.BlsXmd.ARM64 (addr)
open EthLib.Cryptography.Bls (G2)

def chunk (p : Address) (i : Fin 4) : Region := ⟨p + BitVec.ofNat 64 (48 * i.val),48⟩
def fieldAt (m : Arm64.Memory) (p : Address) (i : Fin 4) :=
  (readWords m (chunk p i).base).bytes

variable {l : Layout} {p top : Address} {depth own saved gap child count : Nat}
  {m n o : Arm64.Memory} {i j : Fin 4}

theorem chunk_valid (v : (⟨p,192⟩ : Region).Valid) (i : Fin 4) : (chunk p i).Valid :=
  regionSlice_valid ⟨p,192⟩ (48 * i.val) 48 v (by change _ ≤ 192;omega)

theorem chunk_inside (v : (⟨p,192⟩ : Region).Valid) (i : Fin 4) (q : Address)
    (h : (chunk p i).Contains q) : (⟨p,192⟩ : Region).Contains q :=
  regionSlice_inside ⟨p,192⟩ (48 * i.val) 48 v (by change _ ≤ 192;omega) q h

theorem chunk_apart (v : (⟨p,192⟩ : Region).Valid) (lt : j.val < i.val) :
    (chunk p j).Disjoint (chunk p i) :=
  regionSlices_disjoint ⟨p,192⟩ (48 * j.val) 48 (48 * i.val) 48 v (by omega) (by change _ ≤ 192;omega)

theorem field_keep (v : (⟨p,192⟩ : Region).Valid) (h : Same m n (chunk p i)) :
    fieldAt n p i = fieldAt m p i := by
  have w := h.word (chunk_valid v i)
  have a := w 0 (by change 0+8 ≤ 48;decide)
  simp only [addr,BitVec.add_zero] at a
  unfold fieldAt readWords
  rw [a]
  exact congrArg Crypto.BlsFpNeg.Words.bytes (by
    congr 1
    all_goals first
      | exact w 8 (by change 8+8 ≤ 48;decide)
      | exact w 16 (by change 16+8 ≤ 48;decide)
      | exact w 24 (by change 24+8 ≤ 48;decide)
      | exact w 32 (by change 32+8 ≤ 48;decide)
      | exact w 40 (by change 40+8 ≤ 48;decide))

def coords (m : Arm64.Memory) (p : Address) :=
  ((readFp2 m p).values,(readFp2 m (p+96#64)).values)

structure Packing (l : Layout) (top : Address) (depth own count : Nat)
    (m n : Arm64.Memory) : Prop where
  fits : l.fits
  valid : ∀ i, Crypto.BlsFpNeg.Valid (fieldAt n (savedAt top own) i)
  encoded : ∀ i : Fin 4, i.val < count → (fieldAt n l.output i).toList =
    BlsFpToBytes.reference (fieldAt n (savedAt top own) i)
  goal : ∀ t : Arm64.Memory, (∀ i, (fieldAt t l.output i).toList =
    BlsFpToBytes.reference (fieldAt n (savedAt top own) i)) →
    status l.msg l.dst l.scratch.bytes = 0#64 ∧
      ∃ b, reference l.msg l.dst = .ok b ∧ b.data.toList = fields t l.output
  access : Retained m n
  frame : ∀ q, ¬l.work.Contains q → ¬l.out.Contains q → ¬(stackRegion top depth).Contains q →
    n.cells q = m.cells q

theorem Packing.start {q : G2} {u : Arm64.Memory} (h : Computed l u q)
    (fits : l.fits) (finite : q.isInfinity = false)
    (v : coords n (savedAt top own) = BlsG2Affine.reference (readPoint u l.temp))
    (e : Hashed l top depth m n) : Packing l top depth own 0 m n := by
  let p := savedAt top own
  let x := (readFp2 n p).bytes
  let y := (readFp2 n (p+96#64)).bytes
  have matched : (representative x,representative y) =
      BlsG2Affine.reference (readPoint u l.temp) := by
    simp only [x,y,BlsFp2Add.Coefficients.bytes,representative,BlsFpNeg.ofLE_words]
    exact v
  have valid := encoded_fields x y (BlsG2Affine.decode (readPoint u l.temp)).toAffine matched
  have zero : fieldAt n (savedAt top own) 0 = x.c0 := by
    change (readWords n (p+0#64)).bytes = (readWords n p).bytes
    rw [BitVec.add_zero]
  have last : fieldAt n (savedAt top own) 3 = y.c1 := by
    change (readWords n (p+144#64)).bytes = (readWords n (p+96#64+48#64)).bytes
    rw [BitVec.add_assoc]
    rfl
  refine ⟨fits,?_,fun i k => by omega,?_,e.access,fun r a _ b => e.frame r a b⟩
  · intro i
    fin_cases i
    · exact zero.symm ▸ valid.1.1
    · exact valid.1.2
    · exact valid.2.1.1
    · exact last.symm ▸ valid.2.1.2
  · intro t all
    have yes := (projected _ _ h.point).1.trans finite
    refine field_output (a := readPoint u l.temp) fits ⟨q,h.value,h.point⟩ yes matched ?_
      (all 1) (all 2) ?_
    · have fst := all 0
      rw [zero] at fst
      change (readWords t (l.output+0#64)).bytes.toList = _ at fst
      rw [BitVec.add_zero] at fst
      exact fst
    · have endEq := all 3
      rw [last] at endEq
      exact endEq

theorem Packing.finish (h : Packing l top depth own 4 m n) :
    Answer l top depth m n 0#64 := by
  have done := h.goal n (fun i => h.encoded i i.isLt)
  exact ⟨done.1.symm,fun _ => done.2,fun bad => False.elim (bad rfl),
    fun bad => by contradiction,h.access,h.frame⟩

#print axioms chunk_valid
#print axioms chunk_inside
#print axioms chunk_apart
#print axioms field_keep
#print axioms Packing.start
#print axioms Packing.finish

end Crypto.BlsHashToG2
