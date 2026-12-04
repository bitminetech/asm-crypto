import Proofs.KzgBitReversal.RISCV64Effects
import Proofs.KzgBitReversal.ReverseWords
import Proofs.KzgCellIndices.IndexWord

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)

def repeatReverse (step finish : CPU → CPU) : Nat → CPU → CPU
  | 0, s => finish s
  | n + 1, s => repeatReverse step finish n (step s)

abbrev runReverse := repeatReverse (execute reverseStep) (execute reverseFinish)

attribute [local irreducible] execute

structure ReverseResult (s out : CPU) (n : Nat) : Prop where
  value : out.reg 17#5 = reverseWordLoop n (s.reg 15#5) (s.reg 17#5)
  pc : out.pc = s.pc + 20#64
  memory : out.mem = s.mem

private theorem zero_result (s : CPU) (count : s.reg 16#5 = 0#64) :
    ReverseResult s (execute reverseFinish s) 0 := by
  obtain ⟨pc, regs, memory⟩ := reverse_finish s count
  have accum : (execute reverseFinish s).reg 17#5 = s.reg 17#5 := by
    simp only [Crypto.RISCV64.CPU.reg, regs]
  exact ⟨accum, pc, memory⟩

private theorem next_result (n : Nat) (s : CPU) (fits : n + 1 < 2 ^ 64)
    (count : s.reg 16#5 = BitVec.ofNat 64 (n + 1))
    (rest : ∀ t : CPU, t.reg 16#5 = BitVec.ofNat 64 n → ReverseResult t (runReverse n t) n) :
    ReverseResult s (runReverse n (execute reverseStep s)) (n + 1) := by
  obtain ⟨subtract, positive, _⟩ := Crypto.KzgCellIndices.count_successor n fits
  have nonzero : s.reg 16#5 ≠ 0#64 := fun zero => positive (count.symm.trans zero)
  let middle := execute reverseStep s
  obtain ⟨pc, source, remaining, accum, memory⟩ := reverse_continue s nonzero
  have remaining' : middle.reg 16#5 = BitVec.ofNat 64 n :=
    remaining.trans ((congrArg (· - 1#64) count).trans subtract)
  have tail := rest middle remaining'
  refine ⟨?_, tail.pc.trans (congrArg (· + 20#64) pc), tail.memory.trans memory⟩
  rw [tail.value]
  change reverseWordLoop n (middle.reg 15#5) (middle.reg 17#5) =
    reverseWordLoop n (s.reg 15#5 >>> (1 : Nat)) (appendBit (s.reg 15#5) (s.reg 17#5))
  rw [show middle.reg 15#5 = _ from source, show middle.reg 17#5 = _ from accum]
  rfl

attribute [local irreducible] repeatReverse

theorem run_reverse (n : Nat) (s : CPU) (fits : n < 2 ^ 64)
    (count : s.reg 16#5 = BitVec.ofNat 64 n) : ReverseResult s (runReverse n s) n := by
  induction n generalizing s with
  | zero =>
    rw [runReverse, repeatReverse.eq_1]
    exact zero_result s count
  | succ n ih =>
    rw [runReverse, repeatReverse.eq_2]
    have smaller : n < 2 ^ 64 := Nat.lt_of_succ_lt fits
    exact next_result n s fits count (fun t ct => ih t smaller ct)

end Crypto.KzgBitReversal.RISCV64
