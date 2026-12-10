import Proofs.BlsFpSqrt.RISCVStandardDecisionReplay
import Proofs.BlsG1Neg.RISCV64CopyLoop

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (Replay loaded CodeGrants DataGrants dataGrants_append execute)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.BlsG1Neg.RISCV64 (copyIterations copyWord copy_word_effect)

set_option maxRecDepth 8192 in
theorem copy_replay {base : Addr} (n : Nat) (s : CPU)
    (counter : s.reg 7#5 = BitVec.ofNat 64 n) (fits : n < 2 ^ 64)
    (pc : s.pc = base + 104#64)
    (code : loaded riscvInstructions base s) (grants : CodeGrants riscvInstructions base s)
    (data : DataGrants (copyIterations n) s) :
    ∃ events, Replay riscvInstructions base s (copyIterations n) events
      (execute (copyIterations n) s) := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    rw [copyIterations, dataGrants_append] at data
    obtain ⟨first, loop⟩ := wrapper_fragment spans_checked.2.2.2.2.2.2.1 pc code grants data.1
    by_cases last : n = 0
    · subst n
      exact ⟨first, by simpa only [copyIterations, List.append_nil] using loop⟩
    · let next := execute copyWord s
      have nextCounter : next.reg 7#5 = BitVec.ofNat 64 n := by
        obtain ⟨_, _, _, count, _⟩ := copy_word_effect s
        rw [show next.reg 7#5 = _ from count, counter, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      have branch : s.reg 7#5 ≠ 1#64 := by
        intro one
        have value := congrArg BitVec.toNat (counter.symm.trans one)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at value
        exact last (by omega)
      have nextPC : next.pc = base + 104#64 := by
        obtain ⟨_, _, _, _, move⟩ := copy_word_effect s
        exact (show next.pc = _ from move).trans (by rw [if_neg branch, pc])
      obtain ⟨nextCode, nextGrants⟩ := loop.keeps_code code grants
      obtain ⟨rest, later⟩ := ih next nextCounter (by omega) nextPC nextCode nextGrants data.2
      exact ⟨first ++ rest, by simpa only [copyIterations, execute_append] using loop.append later⟩

end Crypto.BlsFpSqrt.RISCV64.Standard
