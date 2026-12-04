import Proofs.KzgCellIndices.RISCV64Serial

namespace Crypto.KzgCellIndices.RISCV64

open Crypto.RISCV64
open Crypto.Reference.KzgCellIndices

structure Outcome (s out : CPU) (status : Status) : Prop where
  value : out.reg 10 = BitVec.ofNat 64 status.number
  returnTo : out.pc = s.reg 1 &&& ~~~(1 : Addr)
  memory : out.mem = s.mem
  preserved : ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 10#5 → r ≠ 11#5 → out.reg r = s.reg r

theorem finish_outcome (s : CPU) (status : Status) :
    Outcome s (run (returnCode status) s) status := by
  obtain ⟨pc, statusValue, memory, registers⟩ := return_effect s status
  exact ⟨statusValue, pc, memory, fun r _ _ unchanged _ => registers r unchanged⟩

theorem Outcome.prepend {s next out : CPU} {status : Status}
    (tail : Outcome next out status)
    (returnAddress : next.reg 1 = s.reg 1) (memory : next.mem = s.mem)
    (kept : ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 10#5 → r ≠ 11#5 → next.reg r = s.reg r) :
    Outcome s out status :=
  ⟨tail.value, by rw [tail.returnTo, returnAddress], tail.memory.trans memory,
    fun r h5 h6 h10 h11 => (tail.preserved r h5 h6 h10 h11).trans (kept r h5 h6 h10 h11)⟩

theorem scan_outcome (length : Nat) (s : CPU) (lengthFits : length < 2 ^ 64)
    (count : s.reg 11 = BitVec.ofNat 64 length) (limitValue : s.reg 6 = 128) :
    let indices := inputs s.mem.read64 (s.reg 10) length
    Outcome s (run (scanCode indices) s) (check indices) := by
  induction length generalizing s with
  | zero => exact finish_outcome s .ok
  | succ length ih =>
      dsimp only
      rw [inputs_succ]
      let index := encodeIndex (s.mem.read64 (s.reg 10))
      let rest := inputs s.mem.read64 (s.reg 10 + 8) length
      let checked := run [readIndex, branchInvalid] s
      change Outcome s (run (scanCode (index :: rest)) s) (check (index :: rest))
      obtain ⟨_, _, limitAfter, ptrAfter, countAfter, memoryAfter, keptAfter⟩ := read_and_branch s limitValue
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · rw [check_cons_valid rest valid]
        simp only [scanCode, if_pos valid, run_append]
        let next := run [advanceInput, decrement, branchRemaining] checked
        obtain ⟨_, limitNext, ptrNext, countNext, memoryNext, keptNext⟩ := advance_and_loop checked
        have decreased := (count_successor length lengthFits).1
        have setCount : next.reg 11 = BitVec.ofNat 64 length := by
          calc
            next.reg 11 = checked.reg 11 - 1 := countNext
            _ = BitVec.ofNat 64 length := by rw [countAfter, count]; exact decreased
        have memSame : next.mem = s.mem := memoryNext.trans memoryAfter
        have pointer : next.reg 10 = s.reg 10 + 8 := by rw [ptrNext, ptrAfter]
        have nextIndices : inputs next.mem.read64 (next.reg 10) length = rest := by
          rw [memSame, pointer]
        have remainder := ih next (by omega) setCount (limitNext.trans limitAfter)
        simp only [nextIndices] at remainder
        refine remainder.prepend ?_ memSame ?_
        · exact (keptNext 1 (by decide) (by decide)).trans (keptAfter 1 (by decide))
        · intro r h5 _ h10 h11
          exact (keptNext r h10 h11).trans (keptAfter r h5)
      · rw [check_cons_invalid rest (Nat.le_of_not_gt valid)]
        simp only [scanCode, if_neg valid, run_append]
        refine (finish_outcome checked .cellIndex).prepend (keptAfter 1 (by decide)) memoryAfter ?_
        intro r h5 _ _ _
        exact keptAfter r h5

end Crypto.KzgCellIndices.RISCV64
