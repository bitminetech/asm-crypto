import Proofs.P256ModMul.X86RoundPieces

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word addWord addWord_result)
open Crypto.Kzg.FrMul (pack pack_append wordRadix multiplyLimbs)
open Crypto.Kzg.FrMul.X86_64 (inputWord limbWords topPlusOne)

private theorem execute_append (left right : List Instr) (s : Cpu) :
    execute (left ++ right) s = execute right (execute left s) := by
  simp only [execute, List.foldl_append]

def roundKeeps : List GPR := [.rdi, .rsi, .rbx, .rcx, .rsp]

structure RoundFrame (s t : Cpu) : Prop where
  mem : t.mem = s.mem
  live : t.ms = none
  kept : ∀ r ∈ roundKeeps, t.regs.get r = s.regs.get r

theorem RoundFrame.trans {s t u : Cpu} (a : RoundFrame s t) (b : RoundFrame t u) : RoundFrame s u :=
  ⟨b.mem.trans a.mem, b.live, fun r h => (b.kept r h).trans (a.kept r h)⟩

private theorem table_frame {before after : Cpu} (frame : RoundFrame before after) :
    modulusWords after = modulusWords before ∧ inverseWord after = inverseWord before ∧
      leftWords after = leftWords before := by
  simp only [modulusWords, inverseWord, leftWords, inputWord, frame.mem,
    frame.kept .rcx (by simp [roundKeeps]), frame.kept .rsi (by simp [roundKeeps]), and_self]

theorem RoundFrame.input {s t : Cpu} (frame : RoundFrame s t) (off : Word) :
    inputWord t .rbx off = inputWord s .rbx off := by
  simp only [inputWord, frame.mem, frame.kept .rbx (by simp [roundKeeps])]

theorem RoundFrame.left {s t : Cpu} (frame : RoundFrame s t) : leftWords t = leftWords s :=
  (table_frame frame).2.2

theorem RoundFrame.table {s t : Cpu} (frame : RoundFrame s t) : modulusWords t = modulusWords s :=
  (table_frame frame).1

theorem RoundFrame.inverse {s t : Cpu} (frame : RoundFrame s t) : inverseWord t = inverseWord s :=
  (table_frame frame).2.1

private theorem outside_mac {r : GPR} (which : r ∈ roundKeeps) : r ∉ macClobbers := by
  simp only [roundKeeps, List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with rfl | rfl | rfl | rfl | rfl <;> simp [macClobbers]

private theorem outside_shift {r : GPR} (which : r ∈ roundKeeps) : r ∉ shiftClobbers := by
  simp only [roundKeeps, List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with rfl | rfl | rfl | rfl | rfl <;> simp [shiftClobbers]

private theorem outside_digit {r : GPR} (which : r ∈ roundKeeps) : .r14 ≠ r ∧ .r13 ≠ r := by
  simp only [roundKeeps, List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with rfl | rfl | rfl | rfl | rfl <;> simp

private theorem outside_factor {r : GPR} (which : r ∈ roundKeeps) : .r15 ≠ r := by
  simp only [roundKeeps, List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with rfl | rfl | rfl | rfl | rfl <;> simp

private theorem numeric_mac_top (s t : Cpu) (source digit : GPR)
    (written : topPlusOne t = macWords source digit s) (clear : s.regs.get .r13 = 0#64) :
    (t.regs.get .r13).toNat + 1 < wordRadix := by
  let chunks := [inputWord s source 0, inputWord s source 8, inputWord s source 16, inputWord s source 24]
  let limbs := multiplyLimbs chunks [s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11]
    (s.regs.get digit) 0
  let upper := addWord (s.regs.get .r12) limbs.2 false
  have last := congrArg (fun ws : List Word => ws.getLast?) written
  change some (t.regs.get .r13) = (limbs.1 ++ [upper.1, (addWord (s.regs.get .r13) 0 upper.2).1]).getLast? at last
  simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or,
    clear, Option.some.injEq, addWord_result, BitVec.zero_add] at last
  rw [last]
  cases upper.2 <;> decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem round_effect (s : Cpu) (off : Word) (width : Nat) (live : s.ms = none) :
    let out := execute (round off width) s
    pack (limbWords out) =
      step (pack (modulusWords s)) (inverseWord s).toNat (pack (leftWords s))
        (pack (limbWords s)) (inputWord s .rbx off).toNat ∧
      out.rip = s.rip + (210#64 + BitVec.ofNat 64 width) ∧ RoundFrame s out := by
  let start := execute (digitPrefix off width) s
  let product := execute (mac .rsi .r14) start
  let factored := execute factor product
  let corrected := execute (mac .rcx .r15) factored
  let out := execute shiftLimb corrected
  obtain ⟨reg0, mem0, live0, pc0⟩ := digit_effect s off width live
  obtain ⟨words1, mem1, live1, pc1, kept1⟩ := mac_effect start .rsi .r14 live0
    (by simp [macClobbers]) (by simp [macClobbers])
  obtain ⟨reg2, pc2, mem2, live2⟩ := factor_effect product live1
  obtain ⟨words3, mem3, live3, pc3, kept3⟩ := mac_effect factored .rcx .r15 live2
    (by simp [macClobbers]) (by simp [macClobbers])
  obtain ⟨_, mem4, live4, pc4, kept4⟩ := shift_effect corrected live3
  have frame0 : RoundFrame s start := ⟨mem0, live0, fun r which => by
    obtain ⟨a, b⟩ := outside_digit which
    rw [reg0, Regs.get_set_ne _ _ _ _ a, Regs.get_set_ne _ _ _ _ b]⟩
  have frame1 : RoundFrame start product := ⟨mem1, live1, fun r which => kept1 r (outside_mac which)⟩
  have frame2 : RoundFrame product factored :=
    ⟨mem2, live2, fun r which => by rw [reg2, Regs.get_set_ne _ _ _ _ (outside_factor which)]⟩
  have frame3 : RoundFrame factored corrected := ⟨mem3, live3, fun r which => kept3 r (outside_mac which)⟩
  have frame4 : RoundFrame corrected out := ⟨mem4, live4, fun r which => kept4 r (outside_shift which)⟩
  change start.regs = _ at reg0
  change factored.regs = _ at reg2
  have clear : start.regs.get .r13 = 0#64 := by
    rw [reg0, Regs.get_set_ne _ _ _ _ (by simp), Regs.get_set_same]
    rfl
  have digit : start.regs.get .r14 = inputWord s .rbx off := by rw [reg0, Regs.get_set_same]
  have original : pack (topPlusOne start) = pack (limbWords s) := by
    have words : limbWords start = limbWords s := by
      simp (config := {decide := true}) [limbWords, reg0, Regs.get_set_ne]
    simp [topPlusOne, words, clear, pack_append, pack]
  have first : pack (topPlusOne product) =
      pack (leftWords s) * (inputWord s .rbx off).toNat + pack (limbWords s) := by
    rw [words1, macWords_value _ _ _ (by rw [clear]; decide), digit, original]
    change pack (leftWords start) * _ + _ = _
    rw [frame0.left]
  have factoredWords : topPlusOne factored = topPlusOne product := by
    simp (config := {decide := true}) [topPlusOne, limbWords, reg2, Regs.get_set_ne]
  have factoredTop : (factored.regs.get .r13).toNat + 1 < wordRadix := by
    rw [reg2, Regs.get_set_ne _ _ _ _ (by simp)]
    exact numeric_mac_top start product .rsi .r14 words1 clear
  have second : pack (topPlusOne corrected) =
      pack (topPlusOne product) + correctionWord (inverseWord s).toNat (pack (topPlusOne product)) *
        pack (modulusWords s) := by
    rw [words3, macWords_value _ _ _ factoredTop, factoredWords]
    rw [show (factored.regs.get .r15).toNat = _ from factor_numeric product live1]
    change pack (modulusWords factored) * _ + _ = _
    rw [(frame0.trans (frame1.trans frame2)).table, (frame0.trans frame1).inverse]
    ring
  have run : execute (round off width) s = out := by
    simp only [round, execute_append, out, corrected, factored, product, start]
  change pack (limbWords (execute (round off width) s)) = _ ∧ _ ∧ _
  rw [run]
  refine ⟨?_, ?_, frame0.trans (frame1.trans (frame2.trans (frame3.trans frame4)))⟩
  · rw [show pack (limbWords out) = _ from shift_numeric corrected live3, second, first]
    simp only [step, Nat.add_comm (pack (leftWords s) * _) (pack (limbWords s))]
  · rw [pc4, pc3, pc2, pc1, pc0]
    let bytes := BitVec.ofNat 64 width
    simp only [BitVec.add_assoc]
    change s.rip + (3#64 + (bytes + 207#64)) = s.rip + (210#64 + bytes)
    rw [BitVec.add_comm bytes 207#64, ← BitVec.add_assoc 3#64 207#64 bytes]
    rfl

end Crypto.P256.ModMul.X86_64
