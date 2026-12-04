import Proofs.KzgFrFromBytes.X86Prepared
import Proofs.KzgFrFromBytes.X86Tail
import Reference.KzgFrFromBytes

namespace Crypto.Kzg.FrFromBytes.X86_64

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
open Crypto.Kzg.FrFromDigest (digestWords digestAt digest_words_value radix_squared_canonical referenceBytes reference_mul)
open Crypto.Kzg.FrFromDigest.X86_64 (wideStack stack locals nestedEntry wrapperWrites nestedScratch literal_outside
  outside_offset literal_relative literalMemory literal_words)
open Crypto.HMACSHA256.X86_64 (store64_outside pushedMemory savedBase frame_saved_memory frame_saved_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset bv_add_sub_add_left)
open Crypto.X86_64 (read64_write64)

theorem CallReady.return_word {base : Val} {c : Invocation base} (ready : CallReady c) :
    (called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp) = continueAt base := by
  rw [ready.memory, ready.stack, read64_write64]

theorem CallReady.mul_return {base : Val} {c : Invocation base} (ready : CallReady c) :
    canonical ((called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp)) = true := by
  rw [ready.return_word]
  exact c.nextCanonical

theorem CallReady.saved_base {base : Val} {c : Invocation base} (ready : CallReady c) :
    Crypto.Kzg.FrMul.X86_64.savedBase (called c.cpu) = (wideStack c.cpu).base := by
  rw [Crypto.Kzg.FrMul.X86_64.savedBase, ready.stack, nestedEntry, wideStack, BitVec.sub_sub]
  rfl

theorem CallReady.outside {base : Val} {c : Invocation base} (ready : CallReady c)
    (p : Val) (outside : ¬(wideStack c.cpu).Contains p) : (called c.cpu).mem.read p = c.cpu.mem.read p := by
  have away := caller_outside_delta _ c.stackValid p outside
  have loc : nestedEntry c.cpu = (wideStack c.cpu).base + 40#64 := by
    simp only [nestedEntry, wideStack, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have past : 8 ≤ (p - nestedEntry c.cpu).toNat := by
    rw [loc]
    exact outside_offset _ _ 144 40 8 (by decide) away
  rw [ready.memory, store64_outside _ _ _ _ past]
  exact loaded_outside c p outside

private theorem full_word {base : Val} {c : Invocation base} (ready : CallReady c)
    (r : Region) (valid : r.Valid) (apart : (wideStack c.cpu).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (pushed (called c.cpu)).mem.readSize .q (r.base + BitVec.ofNat 64 off) =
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
  have kept := pushed_byte (called c.cpu) p (by rw [ready.saved_base]; change 144 ≤ _ at past; omega)
  have read := read8_of_cell p kept
  rw [byteView_read, byteView_read] at read
  exact read.trans (ready.outside p outside)


private theorem pool_word {base : Val} (c : Invocation base) (ready : CallReady c)
    (off : Nat) (fits : off + 8 ≤ 40) :
    constantWord (pushed (called c.cpu)) (multiplyBase base) off = constantWord c.cpu (multiplyBase base) off := by
  have read := full_word ready _ c.constantsValid c.stackConstants off fits
  simpa only [constantWord, constantsRegion, Crypto.Kzg.FrMul.X86_64.poolRegion, BitVec.add_assoc,
    ← BitVec.ofNat_add] using read

private theorem radix_word {base : Val} (c : Invocation base) (ready : CallReady c)
    (off : Nat) (fits : off + 8 ≤ 32) :
    (pushed (called c.cpu)).mem.readSize .q ((radixRegion base).base + BitVec.ofNat 64 off) =
      c.cpu.mem.readSize .q ((radixRegion base).base + BitVec.ofNat 64 off) :=
  full_word ready _ c.radixValid c.stackRadix off fits

private theorem radix_words {base : Val} (c : Invocation base) (ready : CallReady c) :
    readLimbs (pushed (called c.cpu)).mem ((called c.cpu).regs.get .rdx) =
      readLimbs c.cpu.mem (radixRegion base).base := by
  have low := radix_word c ready 0 (by decide)
  simp only [BitVec.add_zero] at low
  have addr : (called c.cpu).regs.get .rdx = (radixRegion base).base := ready.right
  rw [addr]
  simp only [readLimbs, ← byteView_read64]
  rw [low, radix_word c ready 8 (by decide), radix_word c ready 16 (by decide), radix_word c ready 24 (by decide)]

private theorem literal_address (s : Cpu) : locals s = (wideStack s).base + 48#64 := by
  simp only [locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem CallReady.literal {base : Val} {c : Invocation base} (r : CallReady c) :
    readLimbs (called c.cpu).mem (locals c.cpu) =
      digestWords (byteView (pushedMemory c.cpu 6)) (c.cpu.regs.get .rsi) := by
  have word (off : Nat) (fits : off < 32) :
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
    simp only [readLimbs, ← byteView_read64]
    rw [low, word 8 (by decide), word 16 (by decide), word 24 (by decide)]
  rw [read, loaded_memory _ c.savedInputFrame, literal_words]

private theorem literal_pushed_word {base : Val} {c : Invocation base} (r : CallReady c) (off : Nat)
    (fits : off + 8 ≤ 32) :
    (pushed (called c.cpu)).mem.readSize .q (locals c.cpu + BitVec.ofNat 64 off) =
      (called c.cpu).mem.readSize .q (locals c.cpu + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  have apart : 40 ≤ (((locals c.cpu + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) -
      Crypto.Kzg.FrMul.X86_64.savedBase (called c.cpu)).toNat := by
    rw [r.saved_base, literal_address, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 48 + (off + j) < 2 ^ 64)]
    omega
  have pixels := read8_of_cell _ (pushed_byte _ _ apart)
  simpa only [byteView_read] using pixels

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
private theorem literal_pushed {base : Val} {c : Invocation base} (r : CallReady c) :
    readLimbs (pushed (called c.cpu)).mem ((called c.cpu).regs.get .rsi) = digestWords (byteView (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6)) (c.cpu.regs.get .rsi) := by
  have literal := r.literal
  rw [r.left]
  have low := literal_pushed_word r 0 (by decide)
  simp only [BitVec.add_zero] at low
  simp only [readLimbs, ← byteView_read64] at literal ⊢
  rw [low, literal_pushed_word r 8 (by decide), literal_pushed_word r 16 (by decide),
    literal_pushed_word r 24 (by decide)]
  exact literal

theorem CallReady.mul_inputs {base : Val} {c : Invocation base} (ready : CallReady c) : MulCPU (called c.cpu) (multiplyBase base) := by
  refine ⟨ready.live, ready.pc, ?_, (pool_word c ready 32 (by decide)).trans c.inverseImage, ?_⟩
  · simp only [correctionConstants, pool_word c ready 0 (by decide), pool_word c ready 8 (by decide),
      pool_word c ready 16 (by decide), pool_word c ready 24 (by decide)]
    exact c.modulusImage
  · rw [pack_words, radix_words c ready, c.radixImage]
    exact radix_squared_canonical

def multiplied (s : Cpu) : Cpu := execute Crypto.Kzg.FrMul.X86_64.program (called s)

private theorem inner_stack {base : Val} (c : Invocation base) (ready : CallReady c) :
    Crypto.Kzg.FrMul.X86_64.stackRegion (called c.cpu) = ⟨(wideStack c.cpu).base,48⟩ := by
  unfold Crypto.Kzg.FrMul.X86_64.stackRegion
  rw [ready.saved_base]

private theorem result_region {base : Val} (c : Invocation base) (ready : CallReady c) :
    Crypto.Kzg.FrMul.X86_64.resultRegion (called c.cpu) = outputRegion c.cpu := by
  unfold Crypto.Kzg.FrMul.X86_64.resultRegion outputRegion
  rw [ready.destination]
  rfl

private theorem stack_full {base : Val} (c : Invocation base) (ready : CallReady c) :
    (Crypto.Kzg.FrMul.X86_64.stackRegion (called c.cpu)).Valid ∧
      (∀ p, (Crypto.Kzg.FrMul.X86_64.stackRegion (called c.cpu)).Contains p → (wideStack c.cpu).Contains p) := by
  rw [inner_stack c ready]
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

theorem CallReady.mul_result {base : Val} {c : Invocation base} (ready : CallReady c) :
    Crypto.Kzg.FrMul.X86_64.NativeResult (called c.cpu) (multiplied c.cpu) (answer c.cpu) := by
  have frame := stack_full c ready
  apply Crypto.Kzg.FrMul.X86_64.native_result _ _ ready.mul_inputs frame.1
  · rw [result_region c ready]; exact c.outputValid
  · rw [result_region c ready]
    exact fun p ⟨h₁,h₂⟩ => c.stackOutput p ⟨frame.2 p h₁,h₂⟩
  · exact ready.mul_return

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem CallReady.mul_value {base : Val} {c : Invocation base} (ready : CallReady c) :
    toLE 32 (answer c.cpu).value = referenceBytes (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rsi)) := by
  have value := ready.mul_result.value
  rw [pack_words, pack_words, literal_pushed ready, radix_words c ready, c.radixImage, digest_preserved c, digest_words_value] at value
  exact congrArg (toLE 32) (value.trans (reference_mul _))

end Crypto.Kzg.FrFromBytes.X86_64
