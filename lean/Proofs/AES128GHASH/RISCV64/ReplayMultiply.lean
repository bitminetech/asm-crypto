import Proofs.AES128GHASH.RISCV64.Fragment
import Proofs.AES128GHASH.RISCV64.Multiply

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)

def multiplyCode : Nat → List GhashOp
  | 0 => []
  | n + 1 => multiplyCode n ++ cycleCode

theorem replay_multiply {base : Addr} (s : CPU) (n : Nat) (fits : n ≤ 128)
    (pc : s.pc = base + 0x208#64) (code : loaded base s) (entry : CodeGrants imageBytes base s)
    (reduction : hasReduction s) (initial : rounds s = 128#64) :
    ∃ obs, Replay base s (multiplyCode n) obs (runMultiply s n) := by
  induction n with
  | zero => exact ⟨[], .nil _⟩
  | succ n ih =>
    let mid := runMultiply s n
    obtain ⟨firstObs, first⟩ := ih (by omega)
    have progress := multiply_effect s reduction 128 n (by decide) (by omega) initial
    have beforePC : mid.pc = base + 0x208#64 := by
      have midPC := progress.2.2.2.2
      simpa [show ¬ (0 < n ∧ n = 128) by omega, pc] using midPC
    have beforeMem : mid.mem = s.mem := progress.2.2.1
    have keptCode : loaded base mid := by unfold loaded; rw [beforeMem]; exact code
    have stillExecutable : CodeGrants imageBytes base mid := ⟨entry.align, by rw [beforeMem]; exact entry.executable⟩
    exact ⟨_, first.append (replay_cycle beforePC keptCode stillExecutable)⟩

#print axioms replay_multiply
end AES128GHASH.RV64
