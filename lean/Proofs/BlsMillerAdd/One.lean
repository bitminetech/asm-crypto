import Proofs.BlsMillerAdd.Transfers

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4400000
set_option exponentiation.threshold 512

namespace Crypto.BlsMillerAdd

open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_outside copied_word
  slice slice_valid slice_inside slices_disjoint prefix_subset prefix_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def fill (m : Arm64.Memory) (dst src : Word) (n : Nat) :=
  writeWords (copyWords m dst src n) (dst + 48#64) (fun _ => 0) n

structure Pool (m : Arm64.Memory) (dst src : Word) : Prop where
  dest : (fp2Region dst).Valid
  source : (copiedRegion src 6).Valid
  separated : (fp2Region dst).Disjoint (copiedRegion src 6)
  value : (readWords m src).value = 2^384 % modulus

variable {m : Arm64.Memory} {dst src : Word}

theorem split_z (valid : (fp2Region dst).Valid) :
    (copiedRegion dst 6).Valid ∧ (copiedRegion (dst + 48#64) 6).Valid ∧
    (copiedRegion dst 6).Disjoint (copiedRegion (dst + 48#64) 6) ∧
    (∀ p, (copiedRegion (dst + 48#64) 6).Contains p → (fp2Region dst).Contains p) := by
  have first : slice (fp2Region dst) 0 48 = copiedRegion dst 6 := by simp [slice,fp2Region,copiedRegion]
  have fits : 48 + 48 ≤ (fp2Region dst).bytes := by change 96 ≤ 96; decide
  have sep := slices_disjoint _ 0 48 48 48 valid (by decide) fits (by decide) (by decide)
  rw [first] at sep
  exact ⟨prefix_valid (count := 12) (by decide) valid, slice_valid _ _ _ valid fits (by decide), sep,
    slice_inside _ _ _ valid fits (by decide)⟩

theorem fill_outside (valid : (fp2Region dst).Valid) (n : Nat) (short : n ≤ 6)
    (p : Word) (no : ¬(fp2Region dst).Contains p) :
    (fill m dst src n).cells p = m.cells p := by
  obtain ⟨_, hi, _, inside⟩ := split_z valid
  have delta := caller_outside_delta _ hi p (fun h => no (inside p h))
  change 48 ≤ (p - (dst + 48#64)).toNat at delta
  rw [fill, writeWords_outside _ _ _ _ p (by omega)]
  exact copied_outside _ _ _ _ (prefix_valid (count := 12) (by omega) valid) p
    (fun h => no (prefix_subset (count := 12) (by omega) h))

theorem Pool.read (pool : Pool m dst src) (i : Nat) (fit : i < 6) :
    (fill m dst src i).read64 (src + BitVec.ofNat 64 (8*i)) =
      m.read64 (src + BitVec.ofNat 64 (8*i)) := by
  apply read64_eq_of_cells
  intro j
  apply fill_outside pool.dest i (by omega)
  intro hit
  apply pool.separated _ ⟨hit, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ pool.source _ (by change 8*i+j.val < 48; omega)

theorem Pool.complete (pool : Pool m dst src) : SetOne dst m (fill m dst src 6) := by
  obtain ⟨lo,hi,sep,_⟩ := split_z pool.dest
  have real : readWords (fill m dst src 6) dst = readWords m src := by
    apply words_from_read
    intro i
    have lane : nthWord (readWords m src) i.val = m.read64 (src + BitVec.ofNat 64 (8*i.val)) := by
      fin_cases i <;> simp [nthWord,readWords]
    rw [lane, ← copied_word m dst src 6 i.val i.isLt (by decide)]
    apply read64_eq_of_cells
    intro j
    apply writeWords_outside _ _ _ 6
    apply caller_outside_delta _ hi
    intro hit
    apply sep _ ⟨?_,hit⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ lo _ (by change 8*i.val+j.val < 48; omega)
  have imag : readWords (fill m dst src 6) (dst + 48#64) = ⟨0,0,0,0,0,0⟩ := by
    apply words_from_read
    intro i
    rw [fill, writeWords_word _ _ _ 6 _ i.isLt (by decide)]
    fin_cases i <;> rfl
  refine ⟨?_, fill_outside pool.dest 6 (by decide)⟩
  rw [readFp2, real, imag]
  exact Prod.ext pool.value rfl

#print axioms split_z
#print axioms fill_outside
#print axioms Pool.read
#print axioms Pool.complete

end Crypto.BlsMillerAdd
