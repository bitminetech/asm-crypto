import Proofs.X25519MulStandard.X86StackProduct
import Proofs.X25519MulStandard.ARM64StackProduct
import Proofs.X86_64.Memory64

namespace Crypto.X25519.Mul.Standard.X86_64


open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append saveWord save_word_effect)
open Crypto.X25519.Add (Word Words B)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

theorem finish_stack_writes (m : Mem) (p : Word) (a b : Words) :
    ((writeColumns p m (productSites.map Prod.fst) (normalizedProduct a b).1).writeSize .q
      (p + 48) (productWord a b 6)).writeSize .q (p + 56) (productWord a b 7) =
        writes m p (productWord a b) 8 := by rfl

theorem current_reads {s t : Cpu} (frame : StackFrame s t) :
    leftWords t = leftWords s ∧ rightWords t = rightWords s := by
  have r0 := frame.reads 0 (by decide)
  have r1 := frame.reads 1 (by decide)
  have r2 := frame.reads 2 (by decide)
  have r3 := frame.reads 3 (by decide)
  exact ⟨by simp [leftWords, r0.1, r1.1, r2.1, r3.1], by simp [rightWords, r0.2, r1.2, r2.2, r3.2]⟩

private def stackTail : List Instr := [saveWord .rsp 48 .r8 5, saveWord .rsp 56 .r9 5]

private theorem stack_tail (s : Cpu) (live : s.ms = none) :
    let t := execute stackTail s
    t.mem = (s.mem.writeSize .q (s.regs.get .rsp + 48) (readAccumulator s).low).writeSize .q
      (s.regs.get .rsp + 56) (readAccumulator s).middle ∧
      t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rdi = s.regs.get .rdi ∧ t.ms = none := by
  simp only [stackTail, execute, List.foldl_cons, List.foldl_nil, save_word_effect _ _ _ _ _ live]
  rw [save_word_effect (base := .rsp) (src := .r9)] <;> try exact live
  exact ⟨rfl, rfl, rfl, live⟩

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem product_effect (s : Cpu) (zero : (readAccumulator s).value = 0) (live : s.ms = none)
    (outside : SeparateScratch s) :
    let t := execute product s
    t.mem = writes s.mem (s.regs.get .rsp) (productWord (leftWords s) (rightWords s)) 8 ∧
      t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rdi = s.regs.get .rdi ∧ t.ms = none := by
  let start := execute (columnInstructions productSites) s
  have schedule := columns_schedule s productSites column_sites_safe (by rw [zero]; decide) live outside
  dsimp only at schedule
  rw [column_values, zero] at schedule
  obtain ⟨carry, _, frame, written⟩ := schedule
  have operands := current_reads frame
  let last := execute (multiplyAccumulate 3 3) start
  have lastValue : columnValue start [(3,3)] = lastColumn (leftWords s) (rightWords s) := by
    have l := congrArg Words.high operands.1
    have r := congrArg Words.high operands.2
    change leftWord start 3 = _ at l
    change rightWord start 3 = _ at r
    simp [columnValue, lastColumn, leftWords, rightWords, l, r]
  have lastFit : (readAccumulator start).value + columnValue start [(3,3)] < B ^ 3 := by
    change (readAccumulator start).value = _ at carry
    rw [carry, lastValue]
    exact (normalizedProduct_top (leftWords s) (rightWords s)).trans (by decide)
  obtain ⟨total, lastFrame⟩ := accumulate_column start [(3,3)] frame.live lastFit
  change (readAccumulator last).value = _ at total
  rw [carry, lastValue] at total
  have words := ARM64.top_words (readAccumulator last) _ total (normalizedProduct_top (leftWords s) (rightWords s))
  have mem : last.mem = _ := lastFrame.memory.trans written
  have sp : last.regs.get .rsp = s.regs.get .rsp := lastFrame.stack.trans frame.stack
  have dest : last.regs.get .rdi = s.regs.get .rdi := lastFrame.target.trans frame.target
  rw [show product = columnInstructions productSites ++ multiplyAccumulate 3 3 ++ stackTail from product_phases]
  simp only [execute_append]
  have tail := stack_tail last lastFrame.live
  refine ⟨?_, tail.2.1.trans sp, tail.2.2.1.trans dest, tail.2.2.2⟩
  have writtenTail := tail.1
  rw [mem, sp, words.1, words.2] at writtenTail
  exact writtenTail.trans (finish_stack_writes _ _ _ _)

theorem writes_byteView (m : Mem) (base : Word) (words : Nat → Word) (n : Nat) :
    byteView (writes m base words n) = writeWords (byteView m) base words n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [writes, byteView_write64, ih, writeWords, Nat.mul_comm n 8]

theorem load_stack_word (m : Mem) (base : Word) (w : Nat → Word) (n i : Nat) (inRange : i < n)
    (fits : 8 * n < 2 ^ 64) :
    (writes m base w n).readSize .q (base + BitVec.ofNat 64 (i * 8)) = w i := by
  rw [byteView_read64, writes_byteView, Nat.mul_comm i 8, writeWords_word _ _ _ _ _ inRange fits]

end Crypto.X25519.Mul.Standard.X86_64
