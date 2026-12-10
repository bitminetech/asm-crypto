import Proofs.BlsG1Neg.RISCV64ActualCall
import Proofs.BlsG1Neg.RISCV64ActualPrefix
import Proofs.BlsG1Neg.RISCV64CopyLoop

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.RISCV64 (copyIterations copy_word_effect)

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.Poly1305.RISCV64
  (CodeGrants DataGrants Op Replay checkFragment dataGrants_append execute fragment_replay loaded)
open Crypto.X25519.Add.RISCV64 (execute_append)

def Site.loopOffset : Site → Nat
  | .x => 38
  | .z => 66
  | .y => 92

theorem Site.loop_checked (site : Site) :
    checkFragment image site.loopOffset Crypto.BlsG1Neg.RISCV64.copyWord = true := by
  cases site <;> decide +kernel

theorem entry_checked :
    checkFragment image 0 entry = true := by decide +kernel

theorem x_setup_checked :
    checkFragment image 32 (copyX.take 3) = true := by decide +kernel

theorem z_setup_checked :
    checkFragment image 56 (copyZ.take 3) = true := by decide +kernel

theorem y_setup_checked :
    checkFragment image 84 (stage.take 3) = true := by decide +kernel

theorem arguments_checked :
    checkFragment image 110 arguments = true := by decide +kernel

theorem call_checked :
    checkFragment image (116 : Nat) [call] = true := by decide +kernel

theorem return_checked :
    checkFragment image ((116 : Nat) + 4) afterCall = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem copy_replay (site : Site) {base : Addr} (n : Nat) (s : CPU)
    (counter : s.reg 7#5 = BitVec.ofNat 64 n) (fits : n < 2 ^ 64)
    (pc : s.pc = base + BitVec.ofNat 64 site.loopOffset)
    (code : loaded image base s) (grants : CodeGrants image base s)
    (data : DataGrants (copyIterations n) s) :
    ∃ events, Replay image base s (copyIterations n) events
      (execute (copyIterations n) s) := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    rw [copyIterations, dataGrants_append] at data
    obtain ⟨first, loop⟩ := fragment_replay site.loop_checked pc code grants data.1
    by_cases last : n = 0
    · subst n
      exact ⟨first, by simpa only [copyIterations, List.append_nil] using loop⟩
    · let next := execute Crypto.BlsG1Neg.RISCV64.copyWord s
      have nextCounter : next.reg 7#5 = BitVec.ofNat 64 n := by
        obtain ⟨_, _, _, count, _⟩ := copy_word_effect s
        rw [show next.reg 7#5 = _ from count, counter, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      have branch : s.reg 7#5 ≠ 1#64 := by
        intro one
        have value := congrArg BitVec.toNat (counter.symm.trans one)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at value
        exact last (by omega)
      have nextPC : next.pc = base + BitVec.ofNat 64 site.loopOffset := by
        obtain ⟨_, _, _, _, move⟩ := copy_word_effect s
        exact (show next.pc = _ from move).trans (by rw [if_neg branch, pc])
      obtain ⟨nextCode, nextGrants⟩ := loop.keeps_code code grants
      obtain ⟨rest, later⟩ := ih next nextCounter (by omega) nextPC nextCode nextGrants data.2
      exact ⟨first ++ rest, by simpa only [copyIterations, execute_append] using loop.append later⟩

end Crypto.BlsG1Neg.RISCV64Actual
