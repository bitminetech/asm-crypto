import Proofs.BlsFp2Sqrt.X86CompareLatch
import Proofs.BlsFp2Sqrt.ARMCheckValue
import Proofs.X86_64.Memory64

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsFp2Sqrt.ARM64 (diffFold read_differences)
open Crypto.BlsFpSqrt (differences_zero)
open Crypto.BlsFpMul.X86_64 (readLimbs)

def compareMany : Nat → Cpu → Cpu
  | 0, s => s
  | n+1, s => compareMany n (comparisonIteration s)

structure CompareResult (s t : Cpu) (n : Nat) : Prop where
  memory : t.mem = s.mem
  live : t.ms = none
  counter : t.regs.get .r9 = 0#64
  combined : t.regs.get .rax = diffFold (byteView s.mem) n (s.regs.get .rcx) (s.regs.get .rdx) (s.regs.get .rax)
  finish : t.rip = if n = 0 then s.rip else s.rip + 22#64

theorem compare_many (n : Nat) (s : Cpu) (live : s.ms = none)
    (count : s.regs.get .r9 = BitVec.ofNat 64 n) (small : n ≤ 6) (entry : canonical s.rip = true) :
    CompareResult s (compareMany n s) n := by
  induction n generalizing s with
  | zero => exact ⟨rfl, live, count, rfl, rfl⟩
  | succ n ih =>
    let next := comparisonIteration s
    have step : CompareStep s next n := compare_iteration s ⟨n, by omega⟩ live count entry
    cases n with
    | zero =>
      refine ⟨step.memory, step.live, step.counter, ?_, step.pc⟩
      exact step.difference.trans (by rw [byteView_read64, byteView_read64]; rfl)
    | succ k =>
      have samePC : next.rip = s.rip := step.pc.trans (if_neg (Nat.succ_ne_zero k))
      have nextEntry : canonical next.rip = true := by rw [samePC]; exact entry
      have rest := ih next step.live step.counter (by omega) nextEntry
      refine ⟨rest.memory.trans step.memory, rest.live, rest.counter, ?_, ?_⟩
      · exact rest.combined.trans (by
          rw [step.memory, step.lhs, step.rhs, step.difference, byteView_read64, byteView_read64]
          rfl)
      · exact rest.finish.trans (by simp only [if_neg (Nat.succ_ne_zero k),
          if_neg (Nat.succ_ne_zero (k+1)), samePC])

private theorem read_limbs_view (m : Mem) (a : Val) :
    readLimbs m a = Crypto.BlsFpNeg.ARM64.readWords (byteView m) a := by
  unfold readLimbs Crypto.BlsFpNeg.ARM64.readWords
  simp only [byteView_read64]
  rfl

theorem comparison_zero (s : Cpu) (live : s.ms = none) (entry : canonical s.rip = true)
    (counter : s.regs.get .r9 = 6#64) (initial : s.regs.get .rax = 0#64) :
    (compareMany 6 s).regs.get .rax = 0#64 ↔
      (readLimbs s.mem (s.regs.get .rcx)).value = (readLimbs s.mem (s.regs.get .rdx)).value := by
  have result := compare_many 6 s live counter (by decide) entry
  rw [result.combined, initial, read_differences, differences_zero, read_limbs_view, read_limbs_view]

end Crypto.BlsFp2Sqrt.X86_64
