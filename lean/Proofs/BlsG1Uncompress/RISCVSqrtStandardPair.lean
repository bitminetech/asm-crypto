import Proofs.BlsG1Uncompress.RISCVSqrtStandardView

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpSqrt.RISCV64.Standard
open Crypto.BlsFpSqrt (reference status)

theorem sqrt_view_input {base : Addr} {cpu : CPU} (h : StandardSqrtCaller base cpu) :
    inputValue (sqrtChild h).cpu = inputValue cpu := by
  simp only [inputValue, sqrtChild, sqrt_view_regions, Crypto.BlsFp6Mul.RISCV64.view_mem,
    readLimbs, Crypto.BlsFp6Mul.RISCV64.restricted_read64]

theorem sqrt_restricted_cell_exclusive (scope : Crypto.Baseline.BorrowScope) (m : Crypto.RISCV64.Memory) (p : Addr)
    (held : scope.exclusive p) : (Crypto.BlsFp6Mul.RISCV64.restrictMem scope m).cells p = m.cells p := by
  have heldProtect : scope.protected p := Or.inr held
  unfold Crypto.BlsFp6Mul.RISCV64.restrictMem Crypto.BlsFp6Mul.RISCV64.restrictPerm
  cases h : m.cells p with
  | none => simp [h]
  | some pair =>
    rcases pair with ⟨perm, byte⟩
    cases perm <;> simp [h, heldProtect, held]

theorem sqrt_view_failure {base : Addr} {actual out small : CPU} (h : StandardSqrtCaller base actual)
    (seen : small = view (scope base (sqrtChild h).cpu) out) (result : SerialResult (sqrtChild h) small)
    (failed : reference (inputValue actual) = none) :
    ∀ p, (outputArea actual).Contains p → out.mem.cells p = actual.mem.cells p := by
  intro p hit
  have outView : (outputArea (sqrtChild h).cpu).Contains p := by
    simpa only [sqrtChild, sqrt_view_regions] using hit
  have invalid : reference (inputValue (sqrtChild h).cpu) = none := by
    simpa only [sqrt_view_input] using failed
  have same := result.failure invalid p outView
  rw [seen] at same
  have own : (scope base (sqrtChild h).cpu).exclusive p := .inl outView
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, sqrt_restricted_cell_exclusive _ _ _ own] at same
  change out.mem.cells p = (view (scope base actual) actual).mem.cells p at same
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem]
    at same
  have ownActual : (scope base actual).exclusive p := .inl hit
  rw [sqrt_restricted_cell_exclusive _ _ _ ownActual] at same
  exact same

theorem sqrt_view_result {base : Addr} {actual out small : CPU} (h : StandardSqrtCaller base actual)
    (seen : small = view (scope base (sqrtChild h).cpu) out) (result : SerialResult (sqrtChild h) small) :
    (∀ n, reference (inputValue actual) = some n → (readLimbs out.mem (outputArea actual).base).value = n) ∧
    out.reg 10#5 = BitVec.ofNat 64 (status (reference (inputValue actual))) ∧
    out.pc = actual.reg 1#5 ∧ out.reg 2#5 = actual.reg 2#5 := by
  have value := result.value
  have code := result.code
  have pc := result.pc
  have stack := result.stack
  rw [seen] at value code pc stack
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n found
    have v := value n (by simpa only [sqrt_view_input] using found)
    simpa only [sqrtChild, sqrt_view_regions, Crypto.BlsFp6Mul.RISCV64.view_mem,
      readLimbs, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using v
  · simpa only [sqrt_view_input, Crypto.BlsFp6Mul.RISCV64.view_register] using code
  · simpa only [sqrtChild, Crypto.BlsFp6Mul.RISCV64.view_pc, Crypto.BlsFp6Mul.RISCV64.view_register] using pc
  · simpa only [sqrtChild, Crypto.BlsFp6Mul.RISCV64.view_register] using stack

theorem sqrt_standard_paired {base : Addr} {s t : CPU}
    (hs : StandardSqrtCaller base s) (ht : StandardSqrtCaller base t)
    (stack : s.reg 2#5 = t.reg 2#5)
    (input : (inputArea s).base = (inputArea t).base)
    (output : (outputArea s).base = (outputArea t).base)
    (link : s.reg 1#5 = t.reg 1#5)
    (acceptSame : accepted s = accepted t) :
    ∃ events outS outT,
      events.length ≤ Crypto.BlsFpSqrt.RISCV64.Standard.instructionBound ∧ Native base s events outS ∧ Native base t events outT ∧
      (∀ n, reference (inputValue s) = some n → (readLimbs outS.mem (outputArea s).base).value = n) ∧
      (∀ n, reference (inputValue t) = some n → (readLimbs outT.mem (outputArea t).base).value = n) ∧
      (reference (inputValue s) = none → ∀ p, (outputArea s).Contains p → outS.mem.cells p = s.mem.cells p) ∧
      (reference (inputValue t) = none → ∀ p, (outputArea t).Contains p → outT.mem.cells p = t.mem.cells p) ∧
      outS.reg 10#5 = BitVec.ofNat 64 (status (reference (inputValue s))) ∧
      outT.reg 10#5 = BitVec.ofNat 64 (status (reference (inputValue t))) ∧
      outS.pc = s.reg 1#5 ∧ outT.pc = t.reg 1#5 ∧ outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      (∀ p, ¬(scope base (sqrtChild hs).cpu).exclusive p → outS.mem.cells p = s.mem.cells p) ∧
      (∀ p, ¬(scope base (sqrtChild ht).cpu).exclusive p → outT.mem.cells p = t.mem.cells p) ∧
      (∀ i : Fin 13, outS.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register = s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
      (∀ i : Fin 13, outT.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register = t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) := by
  let a := sqrtChild hs
  let b := sqrtChild ht
  have same : SamePublic a b := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [a, b, sqrtChild, Crypto.BlsFp6Mul.RISCV64.view_register] using stack
    · simpa only [a, b, sqrtChild, sqrt_view_regions] using input
    · simpa only [a, b, sqrtChild, sqrt_view_regions] using output
    · simpa only [a, b, sqrtChild, Crypto.BlsFp6Mul.RISCV64.view_register] using link
    · simpa only [a, b, Crypto.BlsFpSqrt.RISCV64.Standard.accepted, sqrt_view_input] using acceptSame
  obtain ⟨smallS, smallT, events, count, ps, pt, resultS, resultT, _, _⟩ := paired same
  obtain ⟨outS, pathS, seenS, frameS⟩ := restore_standard_sqrt ps s (sqrtChild_seen hs)
  obtain ⟨outT, pathT, seenT, frameT⟩ := restore_standard_sqrt pt t (sqrtChild_seen ht)
  have left := sqrt_view_result hs seenS resultS
  have right := sqrt_view_result ht seenT resultT
  have savedS : ∀ i : Fin 13, outS.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register = s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
    intro i
    have fact := resultS.saved i
    rw [seenS] at fact
    simpa only [sqrtChild, Crypto.BlsFp6Mul.RISCV64.view_register] using fact
  have savedT : ∀ i : Fin 13, outT.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register = t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
    intro i
    have fact := resultT.saved i
    rw [seenT] at fact
    simpa only [sqrtChild, Crypto.BlsFp6Mul.RISCV64.view_register] using fact
  exact ⟨events, outS, outT, count, pathS, pathT, left.1, right.1, sqrt_view_failure hs seenS resultS, sqrt_view_failure ht seenT resultT, left.2.1, right.2.1,
    left.2.2.1, right.2.2.1, left.2.2.2, right.2.2.2, frameS, frameT, savedS, savedT⟩

end Crypto.BlsG1Uncompress.RISCV64
