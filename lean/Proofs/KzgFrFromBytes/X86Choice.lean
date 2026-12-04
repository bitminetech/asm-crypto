import Proofs.KzgFrFromBytes.X86Call

namespace Crypto.Kzg.FrFromBytes.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Kzg.FrFromDigest (digestWords digest_words_value reverse_load_word)
open Crypto.Kzg.FrFromDigest.X86_64 (literalMemory literal_outside literal_words locals wideStack outside_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory enteredFrame)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def comparedState (s : Cpu) : Cpu := execute compareLimbs (loaded s)
def decided (s : Cpu) : Cpu := step test (comparedState s)

theorem comparison {base : Val} (c : Invocation base) :
    Comparison (loaded c.cpu) (comparedState c.cpu) base :=
  compare_effect _ _ ((loaded_pc c.cpu).trans (congrArg (· + 63#64) c.pc)) (loaded_live c.cpu c.live)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem decided_effect (s : Cpu) (live : s.ms = none) :
    execute (beforeTest ++ [test]) s = decided s := by
  rw [execute_append, beforeTest, execute_append, input_effect _ live]
  rfl

private theorem locals_relative (s : Cpu) : locals s = (wideStack s).base + 48#64 := by
  simp only [locals, wideStack, FrFromDigest.X86_64.stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem saved_relative (s : Cpu) : savedBase s = (wideStack s).base + 88#64 := by
  simp only [savedBase, wideStack, FrFromDigest.X86_64.stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem pushes_outside {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(wideStack c.cpu).Contains p) : (pushedMemory c.cpu 6).read p = c.cpu.mem.read p := by
  have away := caller_outside_delta _ c.stackValid p outside
  have saved : 48 ≤ (p - savedBase c.cpu).toNat := by
    rw [saved_relative]
    exact outside_offset _ _ 144 88 48 (by decide) away
  rw [← frame_saved_memory .key]
  exact frame_saved_outside .key c.cpu p saved

theorem loaded_outside {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(wideStack c.cpu).Contains p) : (loaded c.cpu).mem.read p = c.cpu.mem.read p := by
  have away := caller_outside_delta _ c.stackValid p outside
  have scratch : 32 ≤ (p - locals c.cpu).toNat := by
    rw [locals_relative]
    exact outside_offset _ _ 144 48 32 (by decide) away
  rw [loaded_memory _ c.savedInputFrame, literal_outside _ _ _ _ scratch]
  exact pushes_outside c p outside

private theorem word_preserved {before after : Mem} (c : Invocation base) (r : Region)
    (valid : r.Valid) (apart : (wideStack c.cpu).Disjoint r)
    (frame : ∀ p, ¬(wideStack c.cpu).Contains p → after.read p = before.read p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    after.readSize .q (r.base + BitVec.ofNat 64 off) = before.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  apply frame
  intro member
  apply apart _ ⟨member, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ (by omega)

open FrFromDigest in
theorem digest_preserved {base : Val} (c : Invocation base) :
    digestWords (byteView (pushedMemory c.cpu 6)) (c.cpu.regs.get .rsi) =
      digestWords (byteView c.cpu.mem) (c.cpu.regs.get .rsi) := by
  have agrees := word_preserved c _ c.inputValid c.stackInput (pushes_outside c)
  have src : (inputRegion c.cpu).base = c.cpu.regs.get .rsi := rfl
  have low := agrees 0 (by change 8 ≤ 32; decide)
  simp only [BitVec.add_zero] at low
  simp only [digestWords, ← reverse_load_word, ← byteView_read64, ← src]
  rw [low, agrees 8 (by change 16 ≤ 32; decide), agrees 16 (by change 24 ≤ 32; decide),
    agrees 24 (by change 32 ≤ 32; decide)]

theorem modulus_preserved {base : Val} (c : Invocation base) :
    (readLimbs (loaded c.cpu).mem (modulusAddress base)).value = Crypto.Kzg.FrSub.modulus := by
  have agrees := word_preserved c _ c.constantsValid c.stackConstants (loaded_outside c)
  have low := agrees 0 (by change 8 ≤ 40; decide)
  simp only [BitVec.add_zero] at low
  rw [← constants_address]
  have block : readLimbs (loaded c.cpu).mem (constantsRegion base).base = readLimbs c.cpu.mem (constantsRegion base).base := by
    simp only [readLimbs, ← byteView_read64]
    rw [low, agrees 8 (by change 16 ≤ 40; decide), agrees 16 (by change 24 ≤ 40; decide),
      agrees 24 (by change 32 ≤ 40; decide)]
  rw [block, ← Crypto.Kzg.FrMul.X86_64.pack_words]
  have pool : Crypto.Kzg.FrMul.X86_64.wordsAt c.cpu.mem (constantsRegion base).base =
      Crypto.Kzg.FrMul.X86_64.correctionConstants c.cpu (multiplyBase base) := by
    simp only [Crypto.Kzg.FrMul.X86_64.wordsAt, Crypto.Kzg.FrMul.X86_64.correctionConstants,
      Crypto.Kzg.FrMul.X86_64.constantWord, constantsRegion, Crypto.Kzg.FrMul.X86_64.poolRegion,
      BitVec.add_assoc]
    rfl
  rw [pool]; exact c.modulusImage

attribute [local irreducible] loaded comparedState

theorem comparison_correct {base : Val} (c : Invocation base) :
    (comparedState c.cpu).flags.cf = true ↔ c.valid := by
  rw [(comparison c).borrowResult, borrow_limbs, modulus_preserved c, loaded_stack, loaded_memory _ c.savedInputFrame,
    literal_words, digest_preserved, digest_words_value]
  rfl

theorem decision_effect {base : Val} (c : Invocation base) :
    decided c.cpu = {(comparedState c.cpu) with rip := base + (if (comparedState c.cpu).flags.cf then 112#64 else 151#64)} := by
  have facts := comparison c
  have jump : canonical ((comparedState c.cpu).rip + 41#64) = true := by
    rw [facts.pc, BitVec.add_assoc]
    exact c.rejectCanonical
  rw [decided, test_effect _ facts.live jump, facts.pc]
  split <;> rw [BitVec.add_assoc] <;> rfl

open Classical in
theorem decision_pc {base : Val} (c : Invocation base) :
    (decided c.cpu).rip = if c.valid then base + 112#64 else base + 151#64 := by
  rw [decision_effect]
  by_cases h : c.valid
  · simp [(comparison_correct c).mpr h, h]
  · have rejects : (comparedState c.cpu).flags.cf = false := by
      cases dec : (comparedState c.cpu).flags.cf
      · rfl
      · exact False.elim (h ((comparison_correct c).mp dec))
    simp [rejects, h]

theorem decision_memory {base : Val} (c : Invocation base) : (decided c.cpu).mem = (loaded c.cpu).mem := by
  rw [decision_effect]
  exact (comparison c).memory

theorem decision_reg {base : Val} (c : Invocation base) (r : GPR) (apart : r ≠ .rax) :
    (decided c.cpu).regs.get r = (loaded c.cpu).regs.get r := by
  rw [decision_effect]
  exact (comparison c).registers r apart

theorem decision_live {base : Val} (c : Invocation base) : (decided c.cpu).ms = none := by
  rw [decision_effect]
  exact (comparison c).live

end Crypto.Kzg.FrFromBytes.X86_64
