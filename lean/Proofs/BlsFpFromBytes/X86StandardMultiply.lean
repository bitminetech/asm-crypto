import Proofs.BlsFpFromBytes.X86StandardPrepared

namespace Crypto.BlsFpFromBytes.StandardX86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.Standard
open Crypto.ARM64.Imported (address_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpMul.X86_64.StandardCall (constantWord modulusWords modulusAddress pack_words afterSave pushed_byte wordsAt)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)
open Crypto.BlsFpCanonical.X86_64 (wideStack stack locals nestedEntry literal_relative)
open Crypto.Kzg.FrCanonical.X86_64 (outside_offset)
open Crypto.HMACSHA256.X86_64 (store64_outside pushedMemory savedBase frame_saved_memory frame_saved_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset bv_add_sub_add_left)
open Crypto.X86_64 (read64_write64)

private theorem pack_standard (m : Mem) (p : Val) : pack (wordsAt m p) = (readLimbs m p).value := by
  exact pack_words m p

theorem CallReady.return_word {base : Val} {c : Invocation base} (ready : CallReady c) :
    (called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp) = continueAt base := by
  rw [ready.memory, ready.stack, read64_write64]

theorem CallReady.mul_return {base : Val} {c : Invocation base} (ready : CallReady c) :
    canonical ((called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp)) = true := by
  rw [ready.return_word]
  exact c.nextCanonical

theorem CallReady.saved_base {base : Val} {c : Invocation base} (ready : CallReady c) :
    Crypto.BlsFpMul.X86_64.StandardCall.savedBase (called c.cpu) = (wideStack c.cpu).base := by
  rw [Crypto.BlsFpMul.X86_64.StandardCall.savedBase, ready.stack, nestedEntry, wideStack, BitVec.sub_sub]
  rfl

theorem CallReady.outside {base : Val} {c : Invocation base} (ready : CallReady c)
    (p : Val) (outside : ¬(wideStack c.cpu).Contains p) : (called c.cpu).mem.read p = c.cpu.mem.read p := by
  have away := caller_outside_delta _ c.stackValid p outside
  have loc : nestedEntry c.cpu = (wideStack c.cpu).base + 56#64 := by
    simp only [nestedEntry, wideStack, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have past : 8 ≤ (p - nestedEntry c.cpu).toNat := by
    rw [loc]
    exact outside_offset _ _ 176 56 8 (by decide) away
  rw [ready.memory, store64_outside _ _ _ _ past]
  exact loaded_outside c p outside

private theorem full_word {base : Val} {c : Invocation base} (ready : CallReady c)
    (r : Region) (valid : r.Valid) (apart : (wideStack c.cpu).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (afterSave (called c.cpu)).mem.readSize .q (r.base + BitVec.ofNat 64 off) =
      c.cpu.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  let p := r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j
  have inRegion : r.Contains p := by
    unfold p
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset r valid _ (by omega)
  have outside : ¬(wideStack c.cpu).Contains p := fun hit => apart p ⟨hit, inRegion⟩
  have past := caller_outside_delta _ c.stackValid p outside
  have kept := pushed_byte (called c.cpu) p (by rw [ready.saved_base]; change 176 ≤ _ at past; omega)
  have read := read8_of_cell p kept
  rw [byteView_read, byteView_read] at read
  exact read.trans (ready.outside p outside)


private theorem pool_word {base : Val} (c : Invocation base) (ready : CallReady c)
    (off : Nat) (fits : off + 8 ≤ 56) :
    constantWord (afterSave (called c.cpu)) (multiplyBase base) off = constantWord c.cpu (multiplyBase base) off := by
  have read := full_word ready _ c.constantsValid c.stackConstants off fits
  simpa only [constantWord, constantsRegion, Crypto.BlsFpMul.X86_64.StandardCall.poolRegion, BitVec.add_assoc,
    ← BitVec.ofNat_add] using read

private theorem radix_word {base : Val} (c : Invocation base) (ready : CallReady c)
    (off : Nat) (fits : off + 8 ≤ 48) :
    (afterSave (called c.cpu)).mem.readSize .q ((radixRegion base).base + BitVec.ofNat 64 off) =
      c.cpu.mem.readSize .q ((radixRegion base).base + BitVec.ofNat 64 off) :=
  full_word ready _ c.radixValid c.stackRadix off fits

private theorem radix_words {base : Val} (c : Invocation base) (ready : CallReady c) :
    readLimbs (afterSave (called c.cpu)).mem ((called c.cpu).regs.get .rsi) =
      readLimbs c.cpu.mem (radixRegion base).base := by
  have low := radix_word c ready 0 (by decide)
  simp only [BitVec.add_zero] at low
  have addr : (called c.cpu).regs.get .rsi = (radixRegion base).base := ready.right
  rw [addr]
  simp only [readLimbs]
  rw [low, radix_word c ready 8 (by decide), radix_word c ready 16 (by decide), radix_word c ready 24 (by decide),
    radix_word c ready 32 (by decide), radix_word c ready 40 (by decide)]

private theorem literal_address (s : Cpu) : locals s = (wideStack s).base + 64#64 := by
  simp only [locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem CallReady.literal {base : Val} {c : Invocation base} (r : CallReady c) :
    readLimbs (called c.cpu).mem (locals c.cpu) =
      reverseWords (readLimbs (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6) (inputRegion c.cpu).base) := by
  have word (off : Nat) (fits : off < 48) :
      (called c.cpu).mem.readSize .q (locals c.cpu + BitVec.ofNat 64 off) =
        (loaded c.cpu).mem.readSize .q (locals c.cpu + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    rw [r.memory]
    apply store64_outside
    rw [literal_relative, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + (off + j) < 2 ^ 64)]
    omega
  have low := word 0 (by decide)
  simp only [BitVec.add_zero] at low
  have read : readLimbs (called c.cpu).mem (locals c.cpu) = readLimbs (loaded c.cpu).mem (locals c.cpu) := by
    simp only [readLimbs]
    rw [low, word 8 (by decide), word 16 (by decide), word 24 (by decide), word 32 (by decide), word 40 (by decide)]
  rw [read, loaded_memory _ c.savedInputFrame, literal_words]
  rfl

private theorem literal_pushed_word {base : Val} {c : Invocation base} (r : CallReady c) (off : Nat)
    (fits : off + 8 ≤ 48) :
    (afterSave (called c.cpu)).mem.readSize .q (locals c.cpu + BitVec.ofNat 64 off) =
      (called c.cpu).mem.readSize .q (locals c.cpu + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  have apart : 56 ≤ (((locals c.cpu + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) -
      Crypto.BlsFpMul.X86_64.StandardCall.savedBase (called c.cpu)).toNat := by
    rw [r.saved_base, literal_address, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 64 + (off + j) < 2 ^ 64)]
    omega
  have pixels := read8_of_cell _ (pushed_byte _ _ apart)
  simpa only [byteView_read] using pixels

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
private theorem literal_pushed {base : Val} {c : Invocation base} (r : CallReady c) :
    readLimbs (afterSave (called c.cpu)).mem ((called c.cpu).regs.get .rdi) = reverseWords (readLimbs (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6) (inputRegion c.cpu).base) := by
  have literal := r.literal
  rw [r.left]
  have low := literal_pushed_word r 0 (by decide)
  simp only [BitVec.add_zero] at low
  simp only [readLimbs] at literal ⊢
  rw [low, literal_pushed_word r 8 (by decide), literal_pushed_word r 16 (by decide),
    literal_pushed_word r 24 (by decide), literal_pushed_word r 32 (by decide), literal_pushed_word r 40 (by decide)]
  exact literal

theorem CallReady.mul_inputs {base : Val} {c : Invocation base} (ready : CallReady c) :
    Crypto.BlsFpMul.X86_64.StandardCall.Inputs (called c.cpu) (multiplyBase base) := by
  refine ⟨ready.live, ready.pc, ?_, (pool_word c ready 48 (by decide)).trans c.inverseImage, ?_⟩
  · have same : modulusWords (afterSave (called c.cpu)) (multiplyBase base) = modulusWords c.cpu (multiplyBase base) := by
      have low := pool_word c ready 0 (by decide)
      simp only [constantWord, Nat.add_zero] at low
      simp only [modulusWords, Crypto.BlsFpMul.X86_64.StandardCall.modulusAddress, BitVec.add_assoc]
      rw [low]
      have atOffset (off : Nat) (fit : off + 8 ≤ 56) := pool_word c ready off fit
      simp only [constantWord, BitVec.ofNat_add] at atOffset
      rw [atOffset 8 (by decide), atOffset 16 (by decide), atOffset 24 (by decide),
        atOffset 32 (by decide), atOffset 40 (by decide)]
    exact same.trans c.modulusImage
  · rw [pack_standard, radix_words c ready, c.radixImage]
    exact radixSquared_valid

def multiplied (s : Cpu) : Cpu := execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode (called s)

private theorem inner_stack {base : Val} (c : Invocation base) (ready : CallReady c) :
    Crypto.BlsFpMul.X86_64.StandardCall.stackRegion (called c.cpu) = ⟨(wideStack c.cpu).base,64⟩ := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.stackRegion
  rw [ready.saved_base]

private theorem result_region {base : Val} (c : Invocation base) (ready : CallReady c) :
    Crypto.BlsFpMul.X86_64.StandardCall.resultRegion (called c.cpu) = outputRegion c.cpu := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.resultRegion outputRegion
  rw [ready.destination]
  rfl

private theorem stack_full {base : Val} (c : Invocation base) (ready : CallReady c) :
    (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion (called c.cpu)).Valid ∧
      (∀ p, (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion (called c.cpu)).Contains p → (wideStack c.cpu).Contains p) := by
  rw [inner_stack c ready]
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

theorem CallReady.mul_result {base : Val} {c : Invocation base} (ready : CallReady c) :
    Crypto.BlsFpMul.X86_64.StandardCall.NativeResult (called c.cpu) (multiplied c.cpu) (answer c.cpu) := by
  have frame := stack_full c ready
  apply Crypto.BlsFpMul.X86_64.StandardCall.native_result _ _ ready.mul_inputs frame.1
  · rw [result_region c ready]; exact c.outputValid
  · rw [result_region c ready]
    exact fun p ⟨h₁,h₂⟩ => c.stackOutput p ⟨frame.2 p h₁,h₂⟩
  · exact ready.mul_return

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem CallReady.mul_value {base : Val} {c : Invocation base} (ready : CallReady c) :
    (answer c.cpu).bytes = toLE 48 (Crypto.BlsFpMul.referenceValue (inputValue c.bytes) radixSquared) := by
  have value := ready.mul_result.value
  rw [pack_standard, pack_standard, literal_pushed ready, radix_words c ready, c.radixImage, input_preserved c] at value
  have encoded : (answer c.cpu).bytes = toLE 48 (answer c.cpu).value := by
    rw [← ofLE_words, toLE_ofLE]
  rw [encoded, value]
  unfold Invocation.bytes
  rw [input_words_value]

end Crypto.BlsFpFromBytes.StandardX86_64
