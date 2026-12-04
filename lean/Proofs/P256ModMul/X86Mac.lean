import Proofs.P256ModMul.X86MacLimb

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word addWord addWord_value)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.FrMul (pack pack_append wordRadix multiplyAccumulate multiplyLimbs
  multiplyLimbs_length multiplyLimbs_value)
open Crypto.Kzg.FrMul.X86_64 (inputWord limbWords topPlusOne)

private theorem execute_append (left right : List Instr) (s : Cpu) :
    execute (left ++ right) s = execute right (execute left s) := by
  simp only [execute, List.foldl_append]

def macWords (source digit : GPR) (s : Cpu) : List Word :=
  let chunks := [inputWord s source 0, inputWord s source 8, inputWord s source 16, inputWord s source 24]
  let limbs := multiplyLimbs chunks [s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11]
    (s.regs.get digit) 0
  let upper := addWord (s.regs.get .r12) limbs.2 false
  limbs.1 ++ [upper.1, (addWord (s.regs.get .r13) 0 upper.2).1]

theorem macWords_value (source digit : GPR) (s : Cpu)
    (top : (s.regs.get .r13).toNat + 1 < wordRadix) :
    pack (macWords source digit s) =
      pack [inputWord s source 0, inputWord s source 8, inputWord s source 16, inputWord s source 24] *
        (s.regs.get digit).toNat + pack (topPlusOne s) := by
  let bytes := [inputWord s source 0, inputWord s source 8, inputWord s source 16, inputWord s source 24]
  let words := [s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11]
  let limbs := multiplyLimbs bytes words (s.regs.get digit) 0
  let upper := addWord (s.regs.get .r12) limbs.2 false
  let highest := addWord (s.regs.get .r13) 0 upper.2
  have count : limbs.1.length = 4 := multiplyLimbs_length bytes words (s.regs.get digit) 0 rfl
  have low := multiplyLimbs_value bytes words (s.regs.get digit) 0 rfl
  have high := addWord_value (s.regs.get .r12) limbs.2 false
  have last := addWord_value (s.regs.get .r13) 0 upper.2
  have small : upper.2.toNat ≤ 1 := by cases upper.2 <;> decide
  change pack limbs.1 + wordRadix ^ 4 * limbs.2.toNat =
    pack bytes * (s.regs.get digit).toNat + pack words + 0 at low
  change upper.1.toNat + wordRadix * upper.2.toNat = (s.regs.get .r12).toNat + limbs.2.toNat + 0 at high
  change highest.1.toNat + wordRadix * highest.2.toNat = (s.regs.get .r13).toNat + 0 + upper.2.toNat at last
  have original : topPlusOne s = words ++ [s.regs.get .r12, s.regs.get .r13] := rfl
  change pack (limbs.1 ++ [upper.1, highest.1]) = _
  rw [pack_append, count, original, pack_append]
  change pack limbs.1 + wordRadix ^ 4 * (upper.1.toNat + wordRadix * highest.1.toNat) =
    pack bytes * (s.regs.get digit).toNat +
      (pack words + wordRadix ^ 4 * ((s.regs.get .r12).toNat + wordRadix * (s.regs.get .r13).toNat))
  norm_num [wordRadix] at top low high last ⊢
  omega

def macClobbers : List GPR := [.rax, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13]

private theorem preserves_first {r : GPR} (within : r ∉ macClobbers) :
    r ∉ writesLimb .r8 := by
  simp only [macClobbers, writesLimb, List.mem_cons, List.not_mem_nil, or_false, not_or] at *
  tauto

private theorem preserves_second {r : GPR} (within : r ∉ macClobbers) :
    r ∉ writesLimb .r9 := by
  simp only [macClobbers, writesLimb, List.mem_cons, List.not_mem_nil, or_false, not_or] at *
  tauto

private theorem preserves_third {r : GPR} (within : r ∉ macClobbers) :
    r ∉ writesLimb .r10 := by
  simp only [macClobbers, writesLimb, List.mem_cons, List.not_mem_nil, or_false, not_or] at *
  tauto

private theorem preserves_last {r : GPR} (within : r ∉ macClobbers) :
    r ∉ writesLast := by
  simp only [macClobbers, writesLast, List.mem_cons, List.not_mem_nil, or_false, not_or] at *
  tauto

private theorem keeps_load (s : Cpu) {base : GPR} (off : Word) (n : Nat) (live : s.ms = none) {r : GPR}
    (same : r ≠ .rax) :
    (X86.step (loadWord .rax base off n) s).regs.get r = s.regs.get r := by
  simp only [load_word_effect s .rax base off n live, Regs.get_set_ne _ _ _ _ (Ne.symm same)]

private def executeLoaded (source : GPR) (off : Word) (width : Nat) (code : List Instr) (s : Cpu) : Cpu :=
  execute code (X86.step (loadWord .rax source off width) s)

private theorem loaded_first (s : Cpu) (source digit : GPR) (digitKept : digit ≠ .rax)
    (live : s.ms = none) :
    let out := executeLoaded source 0 3 (firstLimb digit) s
    let answer := multiplyAccumulate (inputWord s source 0) (s.regs.get digit) 0 (s.regs.get .r8)
    out.regs.get .r8 = answer.1 ∧ out.regs.get .rbp = answer.2 ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + 16#64 ∧ ∀ r ∉ writesLimb .r8, out.regs.get r = s.regs.get r := by
  let ready := X86.step (loadWord .rax source 0 3) s
  have hready : ready.ms = none := by simp [ready, load_word_effect, live]
  obtain ⟨low, high, hm, active, pc, kept⟩ := first_limb_effect ready digit hready
  simp only [executeLoaded, load_word_effect _ _ _ _ _ live]
  simp only [ready, load_word_effect _ _ _ _ _ live, Regs.get_set_same, Regs.get_set_ne,
    reduceCtorEq,
    Regs.get_set_ne _ _ _ _ (Ne.symm digitKept), BitVec.add_assoc] at low high hm active pc
  refine ⟨low, high, hm, active, pc, ?_⟩
  intro r h
  have rax : r ≠ .rax := fun error => h (by simp [writesLimb, error])
  simpa only [ready, load_word_effect _ _ _ _ _ live] using
    (kept r h).trans (keeps_load s 0 3 live rax)

private theorem loaded_middle (s : Cpu) (source digit dst : GPR) (off : Word) (digitKept : digit ≠ .rax)
    (dstKept : dst ≠ .rax) (known : dst ∈ ([.r9, .r10] : List GPR)) (live : s.ms = none) :
    let out := executeLoaded source off 4 (middleLimb digit dst) s
    let answer := multiplyAccumulate (inputWord s source off) (s.regs.get digit)
      (s.regs.get .rbp) (s.regs.get dst)
    out.regs.get dst = answer.1 ∧ out.regs.get .rbp = answer.2 ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + 24#64 ∧ ∀ r ∉ writesLimb dst, out.regs.get r = s.regs.get r := by
  let ready := X86.step (loadWord .rax source off 4) s
  have hready : ready.ms = none := by simp [ready, load_word_effect, live]
  obtain ⟨low, high, hm, active, pc, kept⟩ := middle_limb_effect ready digit dst hready known
  simp only [executeLoaded, load_word_effect _ _ _ _ _ live]
  simp only [ready, load_word_effect _ _ _ _ _ live, Regs.get_set_same, Regs.get_set_ne,
    reduceCtorEq,
    Regs.get_set_ne _ _ _ _ (Ne.symm digitKept), Regs.get_set_ne _ _ _ _ (Ne.symm dstKept),
    BitVec.add_assoc] at low high hm active pc
  refine ⟨low, high, hm, active, pc, ?_⟩
  intro r h
  have rax : r ≠ .rax := fun error => h (by simp [writesLimb, error])
  simpa only [ready, load_word_effect _ _ _ _ _ live] using
    (kept r h).trans (keeps_load s off 4 live rax)

private theorem loaded_last (s : Cpu) (source digit : GPR) (digitKept : digit ≠ .rax)
    (live : s.ms = none) :
    let out := executeLoaded source 24 4 (lastLimb digit) s
    let answer := multiplyAccumulate (inputWord s source 24) (s.regs.get digit)
      (s.regs.get .rbp) (s.regs.get .r11)
    let carry := addWord (s.regs.get .r12) answer.2 false
    out.regs.get .r11 = answer.1 ∧ out.regs.get .r12 = carry.1 ∧
      out.regs.get .r13 = (addWord (s.regs.get .r13) 0 carry.2).1 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 28#64 ∧
      ∀ r ∉ writesLast, out.regs.get r = s.regs.get r := by
  let ready := X86.step (loadWord .rax source 24 4) s
  have hready : ready.ms = none := by simp [ready, load_word_effect, live]
  obtain ⟨low, middle, high, hm, active, pc, kept⟩ := last_limb_effect ready digit hready
  simp only [executeLoaded, load_word_effect _ _ _ _ _ live]
  simp only [ready, load_word_effect _ _ _ _ _ live, Regs.get_set_same, Regs.get_set_ne,
    reduceCtorEq,
    Regs.get_set_ne _ _ _ _ (Ne.symm digitKept), BitVec.add_assoc] at low middle high hm active pc
  refine ⟨low, middle, high, hm, active, pc, ?_⟩
  intro r h
  have rax : r ≠ .rax := fun error => h (by simp [writesLast, error])
  simpa only [ready, load_word_effect _ _ _ _ _ live] using
    (kept r h).trans (keeps_load s 24 4 live rax)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 11000000 in
theorem mac_effect (s : Cpu) (source digit : GPR) (live : s.ms = none)
    (sourceKept : source ∉ macClobbers) (digitKept : digit ∉ macClobbers) :
    let out := execute (mac source digit) s
    topPlusOne out = macWords source digit s ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + 92#64 ∧ ∀ r ∉ macClobbers, out.regs.get r = s.regs.get r := by
  let first := executeLoaded source 0 3 (firstLimb digit) s
  let second := executeLoaded source 8 4 (middleLimb digit .r9) first
  let third := executeLoaded source 16 4 (middleLimb digit .r10) second
  let fourth := executeLoaded source 24 4 (lastLimb digit) third
  have rax : digit ≠ .rax := fun error => digitKept (by simp [macClobbers, error])
  obtain ⟨low0, carry0, mem0, live0, pc0, kept0⟩ := loaded_first s source digit rax live
  obtain ⟨low1, carry1, mem1, live1, pc1, kept1⟩ := loaded_middle first source digit .r9 8 rax
    (by simp [writesLimb, writesLast]) (by simp [writesLimb, writesLast]) live0
  obtain ⟨low2, carry2, mem2, live2, pc2, kept2⟩ := loaded_middle second source digit .r10 16 rax
    (by simp [writesLimb, writesLast]) (by simp [writesLimb, writesLast]) live1
  obtain ⟨low3, upper, high, mem3, live3, pc3, kept3⟩ := loaded_last third source digit rax live2
  let a := multiplyAccumulate (inputWord s source 0) (s.regs.get digit) 0 (s.regs.get .r8)
  let b := multiplyAccumulate (inputWord s source 8) (s.regs.get digit) a.2 (s.regs.get .r9)
  let c := multiplyAccumulate (inputWord s source 16) (s.regs.get digit) b.2 (s.regs.get .r10)
  let d := multiplyAccumulate (inputWord s source 24) (s.regs.get digit) c.2 (s.regs.get .r11)
  have unchanged (before after : Cpu) (mem : after.mem = before.mem)
      (reg : after.regs.get source = before.regs.get source) (off : Word) :
      inputWord after source off = inputWord before source off := by simp only [inputWord, mem, reg]
  have read0 := unchanged s first mem0 (kept0 source (preserves_first sourceKept))
  have read1 := unchanged first second mem1 (kept1 source (preserves_second sourceKept))
  have read2 := unchanged second third mem2 (kept2 source (preserves_third sourceKept))
  have dig0 := kept0 digit (preserves_first digitKept)
  have dig1 := kept1 digit (preserves_second digitKept)
  have dig2 := kept2 digit (preserves_third digitKept)
  rw [read0, dig0, carry0, kept0 .r9 (by simp [writesLimb, writesLast])] at low1 carry1
  rw [read1, read0, dig1, dig0, carry1, kept1 .r10 (by simp [writesLimb, writesLast]), kept0 .r10 (by simp [writesLimb, writesLast])] at low2 carry2
  rw [read2, read1, read0, dig2, dig1, dig0, carry2, kept2 .r11 (by simp [writesLimb, writesLast]), kept1 .r11 (by simp [writesLimb, writesLast]),
    kept0 .r11 (by simp [writesLimb, writesLast])] at low3 upper high
  rw [kept2 .r12 (by simp [writesLimb, writesLast]), kept1 .r12 (by simp [writesLimb, writesLast]), kept0 .r12 (by simp [writesLimb, writesLast])] at upper high
  rw [kept2 .r13 (by simp [writesLimb, writesLast]), kept1 .r13 (by simp [writesLimb, writesLast]), kept0 .r13 (by simp [writesLimb, writesLast])] at high
  have final0 := (kept3 .r8 (by simp [writesLimb, writesLast])).trans ((kept2 .r8 (by simp [writesLimb, writesLast])).trans ((kept1 .r8 (by simp [writesLimb, writesLast])).trans low0))
  have final1 := (kept3 .r9 (by simp [writesLimb, writesLast])).trans ((kept2 .r9 (by simp [writesLimb, writesLast])).trans low1)
  have final2 := (kept3 .r10 (by simp [writesLimb, writesLast])).trans low2
  have run : execute (mac source digit) s = fourth := by
    simp only [mac, execute_append, fourth, third, second, first, executeLoaded]
    rfl
  change topPlusOne (execute (mac source digit) s) = _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [run]
  refine ⟨?_, mem3.trans (mem2.trans (mem1.trans mem0)), live3, ?_, ?_⟩
  · change [fourth.regs.get .r8, fourth.regs.get .r9, fourth.regs.get .r10, fourth.regs.get .r11,
      fourth.regs.get .r12, fourth.regs.get .r13] = [a.1, b.1, c.1, d.1, _, _]
    rw [final0, final1, final2, low3, upper, high]
    rfl
  · rw [pc3, pc2, pc1, pc0]
    simp only [BitVec.add_assoc]
    rfl
  · intro r kept
    exact (kept3 r (preserves_last kept)).trans ((kept2 r (preserves_third kept)).trans
      ((kept1 r (preserves_second kept)).trans (kept0 r (preserves_first kept))))

end Crypto.P256.ModMul.X86_64
