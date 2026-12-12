import Proofs.Ed25519PointDecode.ARM64ControlReplay
import Proofs.Ed25519PointDecode.ARM64Sequence
import Proofs.Ed25519PointDecode.RISCV64PrefixContext
import Proofs.Ed25519PointDecode.RISCV64FieldTests

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open PointEncode (Encoding)
open Crypto.X25519.Add (fieldRegion Words ofLE_words B)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Ed25519.PointEncode.ARM64 (slice_inside)

theorem fieldXor_eq_bytes (s : State) (lhs rhs : Nat) :
    fieldXor s lhs rhs = 0#64 ↔
      fieldAt s (localField s lhs).base = fieldAt s (localField s rhs).base := by
  rw [fieldXor_zero]
  constructor
  · intro same
    have words : readWords s.mem (localField s lhs).base = readWords s.mem (localField s rhs).base := by
      have a := same 0
      have b := same 1
      have c := same 2
      have d := same 3
      simp only [fieldWord, BitVec.ofNat_add, ← BitVec.add_assoc, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, BitVec.add_zero] at a b c d
      exact Words.mk.injEq .. |>.mpr ⟨a, b, c, d⟩
    exact congrArg Words.bytes words
  · intro same
    have words := RISCV64.words_injective _ _
      ((ofLE_words (readWords s.mem (localField s lhs).base)).symm.trans
        ((congrArg ofLE same).trans (ofLE_words (readWords s.mem (localField s rhs).base))))
    have h : s.mem.read64 (s.sp + BitVec.ofNat 64 lhs) = s.mem.read64 (s.sp + BitVec.ofNat 64 rhs) ∧
        s.mem.read64 (s.sp + BitVec.ofNat 64 lhs + 8#64) = s.mem.read64 (s.sp + BitVec.ofNat 64 rhs + 8#64) ∧
        s.mem.read64 (s.sp + BitVec.ofNat 64 lhs + 16#64) = s.mem.read64 (s.sp + BitVec.ofNat 64 rhs + 16#64) ∧
        s.mem.read64 (s.sp + BitVec.ofNat 64 lhs + 24#64) = s.mem.read64 (s.sp + BitVec.ofNat 64 rhs + 24#64) :=
      ⟨congrArg Words.low words, congrArg Words.midLow words, congrArg Words.midHigh words, congrArg Words.high words⟩
    intro i
    fin_cases i <;> simp only [fieldWord, BitVec.ofNat_add, ← BitVec.add_assoc, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, BitVec.add_zero] <;> first
      | exact h.1
      | exact h.2.1
      | exact h.2.2.1
      | exact h.2.2.2

theorem fieldOr_eq_zero (s : State) (offset : Nat) :
    fieldOr s offset = 0#64 ↔ fieldAt s (localField s offset).base = PointDecode.zero := by
  rw [fieldOr_zero]
  have shape : (⟨0#64, 0#64, 0#64, 0#64⟩ : Words).bytes = PointDecode.zero := by decide +kernel
  rw [← shape]
  constructor
  · intro same
    apply congrArg Words.bytes
    have a := same 0
    have b := same 1
    have c := same 2
    have d := same 3
    simp only [fieldWord, BitVec.ofNat_add, ← BitVec.add_assoc, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, BitVec.add_zero] at a b c d
    exact Words.mk.injEq .. |>.mpr ⟨a, b, c, d⟩
  · intro same
    have words := RISCV64.words_injective _ _
      ((ofLE_words (readWords s.mem (localField s offset).base)).symm.trans
        ((congrArg ofLE same).trans (ofLE_words ⟨0#64, 0#64, 0#64, 0#64⟩)))
    intro i
    fin_cases i <;> simp only [fieldWord, BitVec.ofNat_add, ← BitVec.add_assoc, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, BitVec.add_zero]
    · exact congrArg Words.low words
    · exact congrArg Words.midLow words
    · exact congrArg Words.midHigh words
    · exact congrArg Words.high words

set_option maxHeartbeats 3000000 in
theorem fieldAt_parity (s : State) (offset : Nat) :
    (ofLE (fieldAt s (localField s offset).base)) % 2 = (fieldWord s offset).toNat % 2 := by
  change (ofLE (readWords s.mem (localField s offset).base).bytes) % 2 = _
  rw [ofLE_words]
  simp only [Words.value, B, Nat.reducePow, readWords, localField, fieldWord, fieldRegion]
  omega

structure CandidateValues (s : State) (ordinate : Encoding) : Prop where
  y : fieldAt s (localField s 0).base = ordinate
  zero : fieldAt s (localField s 288).base = PointDecode.zero
  one : fieldAt s (localField s 320).base = PointDecode.one
  root : fieldAt s (localField s 32).base = (candidateCalls ordinate).root
  v : fieldAt s (localField s 64).base = (candidateCalls ordinate).v
  u : fieldAt s (localField s 96).base = (candidateCalls ordinate).u
  test : fieldAt s (localField s 224).base = freeze (mul
    (mul (candidateCalls ordinate).root (candidateCalls ordinate).root) (candidateCalls ordinate).v)
  positive : fieldAt s (localField s 128).base = freeze (candidateCalls ordinate).u
  negative : fieldAt s (localField s 192).base = freeze (sub PointDecode.zero (freeze (candidateCalls ordinate).u))

set_option maxRecDepth 16000 in
theorem FieldStore.candidate {base : BitVec 64} {s : State} {initial : RISCV64.Fields Encoding}
    (store : FieldStore base s (RISCV64.prefixFields initial 18))
    (zeroIn : initial 288 = PointDecode.zero) (oneIn : initial 320 = PointDecode.one) :
    CandidateValues s (initial 0) := by
  have exactFields := RISCV64.candidateFields_fromSlots RISCV64.fieldOperations initial
  dsimp only at exactFields
  change RISCV64.prefixFields initial 18 0 = _ ∧ _ at exactFields
  rw [zeroIn, oneIn] at exactFields
  obtain ⟨y, z, o, root, v, u, test, positive, negative⟩ := exactFields
  exact ⟨(store.locals 0 (by decide)).trans y, (store.locals 288 (by decide)).trans z,
    (store.locals 320 (by decide)).trans o, (store.locals 32 (by decide)).trans root,
    (store.locals 64 (by decide)).trans v, (store.locals 96 (by decide)).trans u,
    (store.locals 224 (by decide)).trans test, (store.locals 128 (by decide)).trans positive,
    (store.locals 192 (by decide)).trans negative⟩

end Crypto.Ed25519.PointDecode.ARM64
