import Proofs.Ed25519Verify.RISCV64WorkCursor

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.ScalarReduce (modulusWords)
open Crypto.Ed25519.ScalarReduce.RISCV64 (poolRegion modulusDelta)
open Crypto.X25519.Add (ofLE_words Words B)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem poolAddress (base : Addr) : (poolRegion (Reduce.reduceBase base)).base = base + 0x1728#64 := by
  change base + 0x300#64 + modulusDelta = _
  rw [BitVec.add_assoc]
  rfl

theorem scalar_input {base scope root text} (q : EntryInput base scope root text) {s : CPU}
    (loc : Locals root s) (pc : s.pc = base + 78#64)
    (sig : ReadArea (workScope root scope) s (signatureArea root))
    (pool : ReadArea (workScope root scope) s (poolRegion (Reduce.reduceBase base)))
    (linked : ∀ i : Fin 17, s.mem.read64 ((poolRegion (Reduce.reduceBase base)).base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]!) :
    (∀ i (a : Access), a ∈ orderTaps i (orderSetupState (view (workScope root scope) s)) →
      a.permitted (view (workScope root scope) s).mem = true ∧ RAMWindow a.span.1 a.span.2) ∧
    orderedValue (signatureWord (orderSetupState s)) = ofLE (fieldAt s (root.reg 12#5 + 32#64)) ∧
    (∀ i : Fin 4, orderWord (orderSetupState s) i = BitVec.ofNat 64 modulusWords[i.val]!) ∧
    orderedValue (orderWord (orderSetupState s)) = ScalarAdd.order := by
  have sigReg : (orderSetupState s).reg 18 = root.reg 12#5 := (orderSetup_effect s).2.2.1.trans loc.2.2.2.1
  have orderReg : (orderSetupState s).reg 28 = (poolRegion (Reduce.reduceBase base)).base := by
    rw [(orderSetup_effect s).2.1, pc, BitVec.add_assoc, poolAddress]
    rfl
  have modelMem := (orderSetup_effect s).2.2.2.2
  have constant (i : Fin 4) : orderWord (orderSetupState s) i = BitVec.ofNat 64 modulusWords[i.val]! := by
    unfold orderWord
    rw [orderReg, modelMem]
    exact linked ⟨i.val, by have := i.isLt; omega⟩
  refine ⟨?_, ?_, constant, ?_⟩
  · intro i a member
    have src : (orderSetupState (view (workScope root scope) s)).reg 18 = (signatureArea root).base := by
      rw [(orderSetup_effect _).2.2.1, view_register]
      exact loc.2.2.2.1
    have table : (orderSetupState (view (workScope root scope) s)).reg 28 = (poolRegion (Reduce.reduceBase base)).base := by
      rw [(orderSetup_effect _).2.1]
      exact (orderSetup_effect s).2.1.symm.trans orderReg
    rw [orderTaps, src, table] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · apply read_word sig (32 + 8 * i.val)
      · change _ ≤ 64
        have := i.isLt
        omega
      · apply Crypto.Poly1305.RISCV64.aligned_add
        · exact q.signatureAligned
        · fin_cases i <;> decide +kernel
    · apply read_word pool (8 * i.val)
      · change _ ≤ 136
        have := i.isLt
        omega
      · apply Crypto.Poly1305.RISCV64.aligned_add
        · rw [poolAddress]
          exact Crypto.Poly1305.RISCV64.aligned_add _ _ q.key.caller.aligned (by decide)
        · fin_cases i <;> decide +kernel
  · rw [fieldAt, ofLE_words]
    simp only [orderedValue, signatureWord, sigReg, modelMem, memoryWords, Words.value, B, Nat.reducePow,
      BitVec.add_assoc]
    rfl
  · simp only [orderedValue, constant]
    decide +kernel

theorem signatureWords_eq {s t : CPU}
    (h : fieldAt s (s.reg 18#5 + 32#64) = fieldAt t (t.reg 18#5 + 32#64)) :
    ∀ i, signatureWord (orderSetupState s) i = signatureWord (orderSetupState t) i := by
  let u := memoryWords s (s.reg 18#5 + 32#64)
  let v := memoryWords t (t.reg 18#5 + 32#64)
  have uv : u.value = v.value := by
    rw [← ofLE_words, ← ofLE_words]
    exact congrArg ofLE h
  have p0 : u.low.toNat < 2^64 := u.low.isLt
  have p1 : u.midLow.toNat < 2^64 := u.midLow.isLt
  have p2 : u.midHigh.toNat < 2^64 := u.midHigh.isLt
  have q0 : v.low.toNat < 2^64 := v.low.isLt
  have q1 : v.midLow.toNat < 2^64 := v.midLow.isLt
  have q2 : v.midHigh.toNat < 2^64 := v.midHigh.isLt
  simp only [Words.value, B, Nat.reducePow] at uv p0 p1 p2 q0 q1 q2
  have top : u.high.toNat = v.high.toNat := by omega
  have mid : u.midHigh.toNat = v.midHigh.toNat := by omega
  have lower : u.midLow.toNat = v.midLow.toNat := by omega
  have low : u.low.toNat = v.low.toNat := by omega
  intro i
  simp only [signatureWord, (orderSetup_effect s).2.2.1, (orderSetup_effect t).2.2.1,
    (orderSetup_effect s).2.2.2.2, (orderSetup_effect t).2.2.2.2]
  fin_cases i
  · exact BitVec.eq_of_toNat_eq low
  · change s.mem.read64 (s.reg 18#5 + 40#64) = t.mem.read64 (t.reg 18#5 + 40#64)
    rw [show 40#64 = 32#64 + 8#64 from rfl, ← BitVec.add_assoc, ← BitVec.add_assoc]
    exact BitVec.eq_of_toNat_eq lower
  · change s.mem.read64 (s.reg 18#5 + 48#64) = t.mem.read64 (t.reg 18#5 + 48#64)
    rw [show 48#64 = 32#64 + 16#64 from rfl, ← BitVec.add_assoc, ← BitVec.add_assoc]
    exact BitVec.eq_of_toNat_eq mid
  · change s.mem.read64 (s.reg 18#5 + 56#64) = t.mem.read64 (t.reg 18#5 + 56#64)
    rw [show 56#64 = 32#64 + 24#64 from rfl, ← BitVec.add_assoc, ← BitVec.add_assoc]
    exact BitVec.eq_of_toNat_eq top

end Crypto.Ed25519.Verify.RISCV64
