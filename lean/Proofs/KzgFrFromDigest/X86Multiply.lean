import Proofs.KzgFrFromDigest.X86Call
import Reference.KzgFrFromDigest

namespace Crypto.Kzg.FrFromDigest.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrMul (pack)
open Crypto.Kzg.FrMul.X86_64 (constantWord correctionConstants pack_words pushed pushed_byte wordsAt)
open EthLib.Base.ByteOrder (ofLE toLE)

private theorem pool_word {base : Val} (c : Invocation base) (off : Nat) (fits : off + 8 ≤ 40) :
    constantWord (pushed (called c.cpu)) (multiplyBase base) off = constantWord c.cpu (multiplyBase base) off := by
  have inner := c.inner_bound
  have outer := c.outer_bound
  have read := c.ready.full_word inner.1 outer.1 (constantsRegion base) c.constantsValid
    (fun p ⟨a, b⟩ => c.stackConstants p ⟨inner.2 p a, b⟩)
    (fun p ⟨a, b⟩ => c.stackConstants p ⟨outer.2 p a, b⟩)
    off (by exact fits)
  simpa only [constantWord, constantsRegion, Crypto.Kzg.FrMul.X86_64.poolRegion, BitVec.add_assoc,
    ← BitVec.ofNat_add] using read

private theorem radix_word {base : Val} (c : Invocation base) (off : Nat) (fits : off + 8 ≤ 32) :
    (pushed (called c.cpu)).mem.readSize .q ((radixRegion base).base + BitVec.ofNat 64 off) =
      c.cpu.mem.readSize .q ((radixRegion base).base + BitVec.ofNat 64 off) := by
  have inner := c.inner_bound
  have outer := c.outer_bound
  exact c.ready.full_word inner.1 outer.1 (radixRegion base) c.radixValid
    (fun p ⟨a,b⟩ => c.stackRadix p ⟨inner.2 p a,b⟩)
    (fun p ⟨a,b⟩ => c.stackRadix p ⟨outer.2 p a,b⟩)
    off fits

private theorem radix_words {base : Val} (c : Invocation base) :
    readLimbs (pushed (called c.cpu)).mem ((called c.cpu).regs.get .rdx) =
      readLimbs c.cpu.mem (radixRegion base).base := by
  have low := radix_word c 0 (by decide)
  simp only [BitVec.add_zero] at low
  have addr : (called c.cpu).regs.get .rdx = (radixRegion base).base := c.ready.right
  rw [addr]
  simp only [readLimbs, ← byteView_read64]
  rw [low, radix_word c 8 (by decide), radix_word c 16 (by decide), radix_word c 24 (by decide)]

private theorem literal_address (s : Cpu) : locals s = (wideStack s).base + 48#64 := by
  simp only [locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem literal_pushed_word {base : Val} {s : Cpu} (r : CallReady base s) (off : Nat)
    (fits : off + 8 ≤ 32) :
    (pushed (called s)).mem.readSize .q (locals s + BitVec.ofNat 64 off) =
      (called s).mem.readSize .q (locals s + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  have apart : 40 ≤ (((locals s + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) -
      Crypto.Kzg.FrMul.X86_64.savedBase (called s)).toNat := by
    rw [r.saved_base, literal_address, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 48 + (off + j) < 2 ^ 64)]
    omega
  have pixels := read8_of_cell _ (pushed_byte _ _ apart)
  simpa only [byteView_read] using pixels

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
private theorem literal_pushed {base : Val} {s : Cpu} (r : CallReady base s) :
    readLimbs (pushed (called s)).mem ((called s).regs.get .rsi) = digestWords (byteView (Crypto.HMACSHA256.X86_64.pushedMemory s 6)) (s.regs.get .rsi) := by
  have literal := r.multiply_literal
  rw [r.left] at literal ⊢
  have low := literal_pushed_word r 0 (by decide)
  simp only [BitVec.add_zero] at low
  simp only [readLimbs, ← byteView_read64] at literal ⊢
  rw [low, literal_pushed_word r 8 (by decide), literal_pushed_word r 16 (by decide),
    literal_pushed_word r 24 (by decide)]
  exact literal

theorem Invocation.mul_inputs {base : Val} (c : Invocation base) : MulCPU (called c.cpu) (multiplyBase base) := by
  refine ⟨c.ready.live, c.ready.pc, ?_, (pool_word c 32 (by decide)).trans c.inverseImage, ?_⟩
  · simp only [correctionConstants, pool_word c 0 (by decide), pool_word c 8 (by decide),
      pool_word c 16 (by decide), pool_word c 24 (by decide)]
    exact c.modulusImage
  · rw [pack_words, radix_words c, c.radixImage]
    exact radix_squared_canonical

def multiplied (s : Cpu) : Cpu := execute Crypto.Kzg.FrMul.X86_64.program (called s)

private theorem inner_stack {base : Val} (c : Invocation base) :
    Crypto.Kzg.FrMul.X86_64.stackRegion (called c.cpu) = ⟨(wideStack c.cpu).base,48⟩ := by
  unfold Crypto.Kzg.FrMul.X86_64.stackRegion
  rw [c.ready.saved_base]

private theorem result_region {base : Val} (c : Invocation base) :
    Crypto.Kzg.FrMul.X86_64.resultRegion (called c.cpu) = outputRegion c.cpu := by
  unfold Crypto.Kzg.FrMul.X86_64.resultRegion outputRegion
  rw [c.ready.destination]

private theorem stack_full {base : Val} (c : Invocation base) :
    (Crypto.Kzg.FrMul.X86_64.stackRegion (called c.cpu)).Valid ∧
      (∀ p, (Crypto.Kzg.FrMul.X86_64.stackRegion (called c.cpu)).Contains p → (wideStack c.cpu).Contains p) := by
  rw [inner_stack c]
  have h := c.stackValid
  unfold Region.Valid at h
  constructor
  · change (wideStack c.cpu).base.toNat + 48 ≤ 2 ^ 64
    change (wideStack c.cpu).base.toNat + 144 ≤ 2 ^ 64 at h
    omega
  · intro p inside
    change (wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 48 at inside
    change (wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 144
    omega

abbrev answer (s : Cpu) := Crypto.Kzg.FrMul.X86_64.accumWords (Crypto.Kzg.FrMul.X86_64.reducedState (called s))

theorem Invocation.mul_result {base : Val} (c : Invocation base) :
    Crypto.Kzg.FrMul.X86_64.NativeResult (called c.cpu) (multiplied c.cpu) (answer c.cpu) := by
  have frame := stack_full c
  apply Crypto.Kzg.FrMul.X86_64.native_result _ _ c.mul_inputs frame.1
  · rw [result_region c]; exact c.outputValid
  · rw [result_region c]
    exact fun p ⟨h₁,h₂⟩ => c.stackOutput p ⟨frame.2 p h₁,h₂⟩
  · exact c.mul_return

private theorem frameWord {base : Val} (c : Invocation base) (off : Nat) (fits : off + 8 ≤ 32) :
    (byteView (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6)).read64 ((inputRegion c.cpu).base + BitVec.ofNat 64 off) =
    (byteView c.cpu.mem).read64 ((inputRegion c.cpu).base + BitVec.ofNat 64 off) := by
  rw [← byteView_read64, ← byteView_read64]
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  let p := (inputRegion c.cpu).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i
  have inside : (inputRegion c.cpu).Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ c.inputValid _ (by change off + i < 32; omega)
  have past : 48 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase c.cpu).toNat := by
    have loc : (Crypto.HMACSHA256.X86_64.savedBase c.cpu) = (wideStack c.cpu).base + 88#64 := by
      simp only [Crypto.HMACSHA256.X86_64.savedBase, wideStack, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have outside : ¬(wideStack c.cpu).Contains p := fun h => c.stackInput _ ⟨h, inside⟩
    have skip := Crypto.ARM64.Imported.caller_outside_delta _ c.stackValid p outside
    change 144 ≤ (p - (wideStack c.cpu).base).toNat at skip
    rw [loc, ← BitVec.sub_sub, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have := (p - (wideStack c.cpu).base).isLt
    omega
  have saved := Crypto.HMACSHA256.X86_64.frame_saved_outside .key c.cpu p past
  rw [Crypto.HMACSHA256.X86_64.frame_saved_memory] at saved
  exact saved

private theorem digest_kept {base : Val} (c : Invocation base) :
    digestWords (byteView (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6)) (c.cpu.regs.get .rsi) =
      digestWords (byteView c.cpu.mem) (c.cpu.regs.get .rsi) := by
  have addr : (inputRegion c.cpu).base = c.cpu.regs.get .rsi := rfl
  have low := frameWord c 0 (by decide)
  simp only [BitVec.add_zero, addr] at low
  simp only [digestWords, ← reverse_load_word]
  rw [low, ← addr, frameWord c 8 (by decide), frameWord c 16 (by decide), frameWord c 24 (by decide)]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem Invocation.mul_value {base : Val} (c : Invocation base) :
    toLE 32 (answer c.cpu).value = referenceBytes (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rsi)) := by
  have value := c.mul_result.value
  rw [pack_words, pack_words, literal_pushed c.ready, radix_words c, c.radixImage, digest_kept c, digest_words_value] at value
  exact congrArg (toLE 32) (value.trans (reference_mul _))

end Crypto.Kzg.FrFromDigest.X86_64
