import Proofs.BlsFpFromBytes.X86ADXStandardInvocation

namespace Crypto.BlsFpFromBytes.StandardADXX86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.BlsFpCanonical.X86_64 (locals wideStack stack)
open Crypto.Kzg.FrCanonical.X86_64 (outside_offset word_separate)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.X86_64 (read64_write64)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def comparedState (s : Cpu) : Cpu := execute compareLimbs (loaded s)
def decided (s : Cpu) : Cpu := step test (comparedState s)

theorem comparison {base : Val} (c : Invocation base) :
    Comparison (loaded c.cpu) (comparedState c.cpu) base :=
  compare_effect _ _ ((loaded_pc c.cpu).trans (congrArg (· + 87#64) c.pc)) (loaded_live c.cpu c.live)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem decided_effect (s : Cpu) (live : s.ms = none) :
    execute (beforeTest ++ [test]) s = decided s := by
  rw [execute_append, beforeTest, execute_append, input_effect _ live]
  rfl

private theorem locals_relative (s : Cpu) : locals s = (wideStack s).base + 64#64 := by
  simp only [locals, wideStack, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem saved_relative (s : Cpu) : savedBase s = (wideStack s).base + 120#64 := by
  simp only [savedBase, wideStack, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem pushes_outside {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(wideStack c.cpu).Contains p) : (pushedMemory c.cpu 6).read p = c.cpu.mem.read p := by
  have away := caller_outside_delta _ c.stackValid p outside
  have saved : 48 ≤ (p - savedBase c.cpu).toNat := by
    rw [saved_relative]
    exact outside_offset _ _ 176 120 48 (by decide) away
  rw [← frame_saved_memory .key]
  exact frame_saved_outside .key c.cpu p saved

theorem literal_outside (m : Mem) (base p : Val) (words : Words) (outside : 48 ≤ (p - base).toNat) :
    (literalMemory m base words).read p = m.read p := by
  have away (off : Nat) (fit : off + 8 ≤ 48) := outside_offset base p 48 off 8 fit outside
  unfold literalMemory
  rw [store64_outside _ _ _ _ (away 40 (by decide)), store64_outside _ _ _ _ (away 32 (by decide)),
    store64_outside _ _ _ _ (away 24 (by decide)), store64_outside _ _ _ _ (away 16 (by decide)),
    store64_outside _ _ _ _ (away 8 (by decide)), store64_outside _ _ _ _ (by omega)]

theorem literal_words (m : Mem) (p : Val) (value : Words) :
    readLimbs (literalMemory m p value) p = value := by
  have low (memory : Mem) (off : Nat) (w : Val) (apart : 8 ≤ off) (bounds : off + 8 < 2 ^ 64) :
      (memory.writeSize .q (p + BitVec.ofNat 64 off) w).readSize .q p = memory.readSize .q p := by
    simpa only [BitVec.add_zero] using word_separate memory p w 0 off (by omega) (.inl apart)
  simp only [readLimbs, literalMemory]
  rw [low _ 40 _ (by decide) (by decide), low _ 32 _ (by decide) (by decide),
      low _ 24 _ (by decide) (by decide), low _ 16 _ (by decide) (by decide),
      low _ 8 _ (by decide) (by decide), read64_write64]
  rw [word_separate _ p value.w5 8 40 (by decide) (.inl (by decide)),
      word_separate _ p value.w4 8 32 (by decide) (.inl (by decide)),
      word_separate _ p value.w3 8 24 (by decide) (.inl (by decide)),
      word_separate _ p value.w2 8 16 (by decide) (.inl (by decide)),
      read64_write64]
  rw [word_separate _ p value.w5 16 40 (by decide) (.inl (by decide)),
      word_separate _ p value.w4 16 32 (by decide) (.inl (by decide)),
      word_separate _ p value.w3 16 24 (by decide) (.inl (by decide)),
      read64_write64]
  rw [word_separate _ p value.w5 24 40 (by decide) (.inl (by decide)),
      word_separate _ p value.w4 24 32 (by decide) (.inl (by decide)),
      read64_write64]
  rw [word_separate _ p value.w5 32 40 (by decide) (.inl (by decide)),
      read64_write64]
  rw [read64_write64]

theorem loaded_outside {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(wideStack c.cpu).Contains p) : (loaded c.cpu).mem.read p = c.cpu.mem.read p := by
  have away := caller_outside_delta _ c.stackValid p outside
  have scratch : 48 ≤ (p - locals c.cpu).toNat := by
    rw [locals_relative]
    exact outside_offset _ _ 176 64 48 (by decide) away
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

private theorem preserved_words {base : Val} {before after : Mem} (c : Invocation base) (r : Region)
    (valid : r.Valid) (apart : (wideStack c.cpu).Disjoint r) (fits : 48 ≤ r.bytes)
    (frame : ∀ p, ¬(wideStack c.cpu).Contains p → after.read p = before.read p) :
    readLimbs after r.base = readLimbs before r.base := by
  have word (off : Nat) (bounds : off + 8 ≤ 48) :=
    word_preserved c r valid apart frame off (bounds.trans fits)
  have low := word 0 (by decide)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, word 8 (by decide), word 16 (by decide), word 24 (by decide),
      word 32 (by decide), word 40 (by decide)]

theorem input_preserved {base : Val} (c : Invocation base) :
    readLimbs (pushedMemory c.cpu 6) (inputRegion c.cpu).base = readLimbs c.cpu.mem (inputRegion c.cpu).base :=
  preserved_words c _ c.inputValid c.stackInput (Nat.le_refl 48) (pushes_outside c)

theorem modulus_preserved {base : Val} (c : Invocation base) :
    readLimbs (loaded c.cpu).mem (modulusAddress base) = Crypto.BlsFpNeg.modulusWords := by
  rw [← constants_address, preserved_words c _ c.parserValid c.stackParser (by change 48 ≤ 48; decide) (loaded_outside c)]
  exact c.parserImage

attribute [local irreducible] loaded comparedState

theorem comparison_correct {base : Val} (c : Invocation base) :
    (comparedState c.cpu).flags.cf = true ↔ c.valid := by
  rw [(comparison c).borrowResult, modulus_preserved c, loaded_stack, loaded_memory _ c.savedInputFrame,
       literal_words, show c.cpu.regs.get .rdi = (inputRegion c.cpu).base from rfl, input_preserved c,
       Crypto.BlsFpFromBytes.compared]
  unfold Invocation.valid Invocation.bytes
  rw [input_words_value]

theorem decision_effect {base : Val} (c : Invocation base) :
    decided c.cpu = {(comparedState c.cpu) with rip := base + (if (comparedState c.cpu).flags.cf then 160#64 else 199#64)} := by
  have facts := comparison c
  have jump : canonical ((comparedState c.cpu).rip + 41#64) = true := by
    rw [facts.pc, BitVec.add_assoc]
    exact c.rejectCanonical
  rw [decided, test_effect _ facts.live jump, facts.pc]
  split <;> rw [BitVec.add_assoc] <;> rfl

open Classical in
theorem decision_pc {base : Val} (c : Invocation base) :
    (decided c.cpu).rip = if c.valid then base + 160#64 else base + 199#64 := by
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

end Crypto.BlsFpFromBytes.StandardADXX86_64
