import Proofs.BlsFp2Sqrt.RISCVZeroRun
import Proofs.BlsFp2Sqrt.ARMZeroLoop

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp2Sqrt.ARM64 (zeroFold zero_fold)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

structure ZeroResult (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = s.mem
  count : t.reg 7 = 0#64
  bits : t.reg 5 = zeroFold s.mem n (s.reg 29) (s.reg 5)
  pc : t.pc = if n = 0 then s.pc else s.pc + 16#64

theorem zero_many (n : Nat) (s : CPU) (count : s.reg 7 = BitVec.ofNat 64 n) (small : n ≤ 6) :
    ZeroResult s (zeroMany n s) n := by
  induction n generalizing s with
  | zero => exact ⟨rfl, count, rfl, rfl⟩
  | succ n ih =>
    let next := zeroIteration s
    have step : ZeroIter s next n := zero_iter s (by omega) count
    have rest := ih next step.counter (by omega)
    refine ⟨rest.memory.trans step.memory, rest.count, ?_, ?_⟩
    · exact rest.bits.trans (by rw [step.memory, step.work, step.accumulated]; rfl)
    · exact rest.pc.trans (by rw [step.pc, if_neg (Nat.succ_ne_zero n)]; cases n <;> rfl)

theorem scanned_zero (s : CPU) (count : s.reg 7 = 6#64) (clear : s.reg 5 = 0#64) :
    (zeroMany 6 s).reg 5 = 0#64 ↔ (readLimbs s.mem (s.reg 29)).value = 0 := by
  have facts := zero_many 6 s count (by decide)
  rw [facts.bits, clear]
  exact zero_fold _ _

end Crypto.BlsFp2Sqrt.RISCV64
