import Proofs.BlsFpCanonical.X86StandardCall
import Proofs.BlsFpCanonical.WordReference

namespace Crypto.BlsFpCanonical.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg (Words modulus ofLE_words)
open Crypto.BlsFpMul.X86_64.StandardCall (readLimbs)
open Crypto.X86_64 (byteView_read byteView_read64)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpMul.X86_64.StandardCall (constantWord modulusWords modulusAddress pack_words afterSave pushed_byte wordsAt)
open EthLib.Base.ByteOrder (ofLE toLE)

private theorem pool_word {base : Val} (c : Invocation base) (off : Nat) (fits : off + 8 ≤ 56) :
    constantWord (afterSave (called c.cpu)) (multiplyBase base) off = constantWord c.cpu (multiplyBase base) off := by
  have inner := c.inner_bound
  have outer := c.outer_bound
  have read := c.ready.full_word inner.1 outer.1 (constantsRegion base) c.constantsValid
    (fun p ⟨a, b⟩ => c.stackConstants p ⟨inner.2 p a, b⟩)
    (fun p ⟨a, b⟩ => c.stackConstants p ⟨outer.2 p a, b⟩)
    off (by exact fits)
  simpa only [constantWord, constantsRegion, Crypto.BlsFpMul.X86_64.StandardCall.poolRegion, BitVec.add_assoc,
    ← BitVec.ofNat_add] using read

private theorem left_word {base : Val} (c : Invocation base) (off : Nat) (fits : off + 8 ≤ 48) :
    (afterSave (called c.cpu)).mem.readSize .q ((inputRegion c.cpu).base + BitVec.ofNat 64 off) =
      c.cpu.mem.readSize .q ((inputRegion c.cpu).base + BitVec.ofNat 64 off) := by
  have inner := c.inner_bound
  have outer := c.outer_bound
  exact c.ready.full_word inner.1 outer.1 (inputRegion c.cpu) c.inputValid
    (fun p ⟨a,b⟩ => c.stackInput p ⟨inner.2 p a,b⟩)
    (fun p ⟨a,b⟩ => c.stackInput p ⟨outer.2 p a,b⟩)
    off fits

private theorem left_words {base : Val} (c : Invocation base) :
    wordsAt (afterSave (called c.cpu)).mem ((called c.cpu).regs.get .rdi) =
      wordsAt c.cpu.mem (inputRegion c.cpu).base := by
  have low := left_word c 0 (by decide)
  simp only [BitVec.add_zero] at low
  have addr : (called c.cpu).regs.get .rdi = (inputRegion c.cpu).base := c.ready.left
  rw [addr]
  unfold wordsAt
  rw [low, left_word c 8 (by decide), left_word c 16 (by decide), left_word c 24 (by decide), left_word c 32 (by decide), left_word c 40 (by decide)]

private theorem literal_address (s : Cpu) : locals s = (wideStack s).base + 64#64 := by
  simp only [locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem literal_pushed_word {base : Val} {s : Cpu} (r : CallReady base s) (off : Nat)
    (fits : off + 8 ≤ 48) :
    (afterSave (called s)).mem.readSize .q (locals s + BitVec.ofNat 64 off) =
      (called s).mem.readSize .q (locals s + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  have apart : 56 ≤ (((locals s + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) -
      Crypto.BlsFpMul.X86_64.StandardCall.savedBase (called s)).toNat := by
    rw [r.saved_base, literal_address, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 64 + (off + j) < 2 ^ 64)]
    omega
  have pixels := read8_of_cell _ (pushed_byte _ _ apart)
  simpa only [byteView_read] using pixels

private theorem literal_pushed {base : Val} {s : Cpu} (r : CallReady base s) :
    readLimbs (afterSave (called s)).mem ((called s).regs.get .rsi) = (⟨1, 0, 0, 0, 0, 0⟩ : Words) := by
  have literal := r.multiply_literal
  rw [r.right] at literal ⊢
  have low := literal_pushed_word r 0 (by decide)
  simp only [BitVec.add_zero] at low
  simp only [readLimbs] at literal ⊢
  rw [low, literal_pushed_word r 8 (by decide), literal_pushed_word r 16 (by decide),
    literal_pushed_word r 24 (by decide), literal_pushed_word r 32 (by decide),
    literal_pushed_word r 40 (by decide)]
  exact literal

theorem Invocation.mul_inputs {base : Val} (c : Invocation base) : Crypto.BlsFpMul.X86_64.StandardCall.Inputs (called c.cpu) (multiplyBase base) := by
  refine ⟨c.ready.live, c.ready.pc, ?_, (pool_word c 48 (by decide)).trans c.inverseImage, ?_⟩
  · have same : modulusWords (afterSave (called c.cpu)) (multiplyBase base) = modulusWords c.cpu (multiplyBase base) := by
      have low := pool_word c 0 (by decide)
      simp only [constantWord, Nat.add_zero] at low
      simp only [modulusWords, modulusAddress, BitVec.add_assoc]
      rw [low]
      have atOffset (off : Nat) (fit : off + 8 ≤ 56) := pool_word c off fit
      simp only [constantWord, BitVec.ofNat_add] at atOffset
      rw [atOffset 8 (by decide), atOffset 16 (by decide), atOffset 24 (by decide),
        atOffset 32 (by decide), atOffset 40 (by decide)]
    exact same.trans c.modulusImage
  · rw [pack_words, literal_pushed c.ready]
    decide +kernel

def multiplied (s : Cpu) : Cpu := execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode (called s)

private theorem inner_stack {base : Val} (c : Invocation base) :
    Crypto.BlsFpMul.X86_64.StandardCall.stackRegion (called c.cpu) = ⟨(wideStack c.cpu).base, 64⟩ := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.stackRegion
  rw [c.ready.saved_base]

private theorem result_region {base : Val} (c : Invocation base) :
    Crypto.BlsFpMul.X86_64.StandardCall.resultRegion (called c.cpu) = outputRegion c.cpu := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.resultRegion outputRegion
  rw [c.ready.destination]

private theorem stack_full {base : Val} (c : Invocation base) :
    (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion (called c.cpu)).Valid ∧
      (∀ p, (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion (called c.cpu)).Contains p → (wideStack c.cpu).Contains p) := by
  rw [inner_stack c]
  have h := c.stackValid
  unfold Region.Valid at h
  constructor
  · change (wideStack c.cpu).base.toNat + 64 ≤ 2 ^ 64
    change (wideStack c.cpu).base.toNat + 176 ≤ 2 ^ 64 at h
    omega
  · intro p inside
    change (wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 64 at inside
    change (wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 176
    omega

abbrev answer (s : Cpu) := Crypto.BlsFpMul.X86_64.StandardCall.accumWords (Crypto.BlsFpMul.X86_64.StandardCall.reducedState (called s))

theorem Invocation.mul_result {base : Val} (c : Invocation base) :
    Crypto.BlsFpMul.X86_64.StandardCall.NativeResult (called c.cpu) (multiplied c.cpu) (answer c.cpu) := by
  have frame := stack_full c
  apply Crypto.BlsFpMul.X86_64.StandardCall.native_result _ _ c.mul_inputs frame.1
  · rw [result_region c]; exact c.outputValid
  · rw [result_region c]
    exact fun p ⟨h₁,h₂⟩ => c.stackOutput p ⟨frame.2 p h₁,h₂⟩
  · exact c.mul_return

attribute [local irreducible] multiplied called

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem Invocation.mul_value {base : Val} (c : Invocation base) :
    (answer c.cpu).bytes = referenceBytes (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes := by
  have left : pack (wordsAt (afterSave (called c.cpu)).mem ((called c.cpu).regs.get .rdi)) =
      (readLimbs c.cpu.mem (inputRegion c.cpu).base).value :=
    (congrArg pack (left_words c)).trans (pack_words _ _)
  have right : pack (wordsAt (afterSave (called c.cpu)).mem ((called c.cpu).regs.get .rsi)) = one.value :=
    (pack_words _ _).trans (congrArg Words.value (literal_pushed c.ready))
  exact words_reference _ _ c.inputCanonical
    (c.mul_result.value.trans (congrArg₂ Crypto.BlsFpMul.referenceValue left right))

end Crypto.BlsFpCanonical.X86_64.StandardCall
