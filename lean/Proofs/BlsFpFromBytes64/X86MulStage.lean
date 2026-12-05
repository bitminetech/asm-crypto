import Proofs.BlsFpFromBytes64.X86ChildMemory
import Proofs.BlsFpFromBytes64.X86Montgomery

namespace Crypto.BlsFpFromBytes64.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.X86_64 (Inputs readLimbs pack_words wordsAt modulusWords modulusAddress constantWord)
open Crypto.Kzg.FrMul (pack)
open Crypto.ChaCha20.X86_64 (execute)

theorem native_readLimbs (m : Mem) (p : Val) : readLimbs m p = readWords (byteView m) p := by
  simp only [readLimbs, readWords, byteView_read64]
  rfl

theorem pushed_readLimbs {base : Val} (c : Invocation base) {t u : Cpu} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u) {r : Region}
    (valid : r.Valid) (apart : (childFrame c.cpu).Disjoint r) (extent : 48 ≤ r.bytes) :
    readLimbs (childPushed u).mem r.base = readLimbs u.mem r.base := by
  have keep (j : Nat) (fit : j + 8 ≤ 48) := pushed_qword c fixed call valid apart j (by omega)
  have first := keep 0 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at first
  simp only [readLimbs, first, keep 8 (by decide), keep 16 (by decide), keep 24 (by decide),
    keep 32 (by decide), keep 40 (by decide)]

theorem child_mul_inputs {base : Val} (c : Invocation base) {t u : Cpu} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u) (mul : i.callee = .mul)
    (pool : readLimbs u.mem (tableRegion base .mulModulus).base = Crypto.BlsFpNeg.modulusWords)
    (inverse : u.mem.readSize .q ((tableRegion base .mulModulus).base + 48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (right : (readLimbs u.mem (childRight base c.cpu i).base).value < modulus) :
    Inputs u (Image.mul.address base) := by
  obtain ⟨_, _, rightReg⟩ := child_pointers fixed call
  have apart : (childFrame c.cpu).Disjoint (tableRegion base .mulModulus) :=
    fun p hit => c.stackTable .mulModulus p ⟨child_frame_inside c p hit.1, hit.2⟩
  have room : 48 ≤ (tableRegion base .mulModulus).bytes := by change 48 ≤ 56; decide
  have address : modulusAddress (Image.mul.address base) = (tableRegion base .mulModulus).base := rfl
  refine ⟨call.live, by rw [call.pc, mul], ?_, ?_, ?_⟩
  · change readLimbs (childPushed u).mem (modulusAddress (Image.mul.address base)) = _
    rw [address, pushed_readLimbs c fixed call (c.tableValid .mulModulus) apart room]
    exact pool
  · unfold constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change (childPushed u).mem.readSize .q ((tableRegion base .mulModulus).base + 48#64) = _
    rw [pushed_qword c fixed call (c.tableValid .mulModulus) apart 48 (by change 56 ≤ 56; decide)]
    exact inverse
  · rw [pack_words, rightReg, pushed_readLimbs c fixed call (child_right_valid c i) (child_frame_right c i)
      (by rw [child_right_size])]
    exact right

set_option maxRecDepth 12000 in
theorem child_multiply_value {base : Val} (c : Invocation base) {t u v : Cpu} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u) {words : Words}
    (native : MontgomeryResult u v words) :
    words.value = Crypto.BlsFpMul.referenceValue
      (readLimbs u.mem (childLeft c.cpu i).base).value
      (readLimbs u.mem (childRight base c.cpu i).base).value := by
  obtain ⟨_, left, right⟩ := child_pointers fixed call
  rw [native.value, pack_words, pack_words, left, right,
    pushed_readLimbs c fixed call (child_left_valid c i) (child_frame_left c i) (by rw [child_left_size]),
    pushed_readLimbs c fixed call (child_right_valid c i) (child_frame_right c i) (by rw [child_right_size])]

end Crypto.BlsFpFromBytes64.X86_64
