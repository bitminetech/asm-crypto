import Proofs.KzgCellIndices.RISCV64Loop
import Proofs.KzgCellIndices.Fragments

namespace Crypto.KzgCellIndices.RISCV64

open Crypto.RISCV64
open Crypto.Reference.KzgCellIndices
open Crypto.Poly1305.RISCV64 (Replay loaded CodeGrants DataGrants checkFragment fragment_replay)

theorem wrap_execute (ops : List Instruction) (s : CPU) :
    Crypto.Poly1305.RISCV64.execute (ops.map wrap) s = run ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih (i.step s)

private theorem branchData (s : CPU) (aligned : (s.reg 10).toNat % 8 = 0)
    (canRead : s.mem.canRead (s.reg 10) 8 = true) :
    DataGrants ([readIndex, branchInvalid].map wrap) s := by
  refine ⟨?_, rfl, trivial⟩
  change ((Access.read (s.reg 10 + 0#64) .double).permitted s.mem && true) = true
  simpa [Access.permitted, Width.bytes] using And.intro aligned canRead

private theorem exitReplay {base : Addr} (s : CPU) (status : Status)
    (pc : s.pc = base + (if status = .ok then 20 else 24))
    (image : loaded instructions base s) (exec : CodeGrants instructions base s) :
    ∃ events, Replay instructions base s ((returnCode status).map wrap) events
      (run (returnCode status) s) := by
  rw [← wrap_execute]
  cases status with
  | ok =>
      exact fragment_replay fragments_checked.2.2.2.2.1 (by exact pc) image exec (by exact ⟨rfl, rfl, trivial⟩)
  | cellIndex =>
      exact fragment_replay fragments_checked.2.2.2.2.2 (by exact pc) image exec (by exact ⟨rfl, rfl, trivial⟩)

theorem scan_replay {base : Addr} (n : Nat) (s : CPU)
    (start : s.pc = base + (if n = 0 then 20 else 6))
    (fits : n < 2 ^ 64) (count : s.reg 11 = BitVec.ofNat 64 n) (bound : s.reg 6 = 128)
    (image : loaded instructions base s) (exec : CodeGrants instructions base s)
    (reads : ∀ j < n, let address := s.reg 10 + BitVec.ofNat 64 (8 * j)
       address.toNat % 8 = 0 ∧ s.mem.canRead address 8 = true) :
    let indices := inputs s.mem.read64 (s.reg 10) n
    ∃ events, Replay instructions base s ((scanCode indices).map wrap) events
      (run (scanCode indices) s) := by
  induction n generalizing s with
  | zero => exact exitReplay s .ok (by exact start) image exec
  | succ n rest =>
      dsimp only
      rw [inputs_succ]
      let index := encodeIndex (s.mem.read64 (s.reg 10))
      let indices := inputs s.mem.read64 (s.reg 10 + 8) n
      change ∃ events, Replay instructions base s ((scanCode (index :: indices)).map wrap)
        events (run (scanCode (index :: indices)) s)
      let checked := run [readIndex, branchInvalid] s
      have source := reads 0 (by omega)
      change (s.reg 10 + 0#64).toNat % 8 = 0 ∧ s.mem.canRead (s.reg 10 + 0#64) 8 = true at source
      rw [BitVec.add_zero] at source
      have data := branchData s source.1 source.2
      have testCode : checkFragment instructions 6 ([readIndex, branchInvalid].map wrap) = true :=
        fragments_checked.2.2.1
      obtain ⟨frontEvents, front⟩ := fragment_replay testCode
        (by exact start) image exec data
      rw [wrap_execute] at front
      obtain ⟨checkedPC, _, checkedBound, checkedPtr, checkedCount, checkedMem, _⟩ :=
        read_and_branch s bound
      have checkedLoaded : loaded instructions base checked := by
        have memory : checked.mem = s.mem := checkedMem
        unfold loaded
        rw [memory]
        exact image
      have checkedExec : CodeGrants instructions base checked :=
        ⟨exec.align, by
          have memory : checked.mem = s.mem := checkedMem
          rw [memory]
          exact exec.executable⟩
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · have word : (s.mem.read64 (s.reg 10)).toNat < 128 := by
          simpa only [index, indexValue_encode, cellsPerExtendedBlob] using valid
        have pc : checked.pc = base + 14#64 := by
          rw [checkedPC, start, if_neg (by omega : n + 1 ≠ 0), if_pos word, BitVec.add_assoc]
          rfl
        have loopCode : checkFragment instructions 14 ([advanceInput, decrement, branchRemaining].map wrap) = true :=
          fragments_checked.2.2.2.1
        obtain ⟨nextEvents, advance⟩ := fragment_replay loopCode
          pc checkedLoaded checkedExec (by exact ⟨rfl, rfl, rfl, trivial⟩)
        rw [wrap_execute] at advance
        let next := run [advanceInput, decrement, branchRemaining] checked
        obtain ⟨nextPC, nextBound, nextPtr, nextCount, nextMem, _⟩ := advance_and_loop checked
        have memSame : next.mem = s.mem := nextMem.trans checkedMem
        have ptr : next.reg 10 = s.reg 10 + 8 := nextPtr.trans (congrArg (· + 8) checkedPtr)
        have dec : next.reg 11 = BitVec.ofNat 64 n := by
          rw [nextCount, checkedCount, count]
          exact (count_successor n fits).1
        have newPC : next.pc = base + (if n = 0 then 20 else 6) := by
          rw [nextPC, pc, checkedCount, count]
          change base + 14#64 + (if BitVec.ofNat 64 (n + 1) - 1#64 = 0#64 then 6 else -8) = _
          rw [(count_successor n fits).1]
          by_cases last : n = 0
          · simp [last, BitVec.add_assoc]
          · have nz : BitVec.ofNat 64 n ≠ 0#64 := mt (count_successor n fits).2.2.mp last
            simp [last, nz, BitVec.add_assoc]
        have nextLoaded : loaded instructions base next := by
          simpa only [loaded, memSame] using image
        have nextExec : CodeGrants instructions base next :=
          ⟨exec.align, by simpa only [memSame] using exec.executable⟩
        have nextReads : ∀ j < n, let address := next.reg 10 + BitVec.ofNat 64 (8 * j)
            address.toNat % 8 = 0 ∧ next.mem.canRead address 8 = true := by
          intro j fit
          rw [memSame, ptr, BitVec.add_assoc]
          change let address := s.reg 10 + (8#64 + BitVec.ofNat 64 (8 * j))
            address.toNat % 8 = 0 ∧ s.mem.canRead address 8 = true
          rw [← BitVec.ofNat_add]
          simpa only [Nat.mul_add, Nat.mul_one, Nat.add_comm] using reads (j + 1) (by omega)
        obtain ⟨events, replay⟩ := rest next newPC (by omega) dec (nextBound.trans checkedBound)
          nextLoaded nextExec nextReads
        have sameInputs : inputs next.mem.read64 (next.reg 10) n = indices := by
          rw [memSame, ptr]
        simp only [sameInputs] at replay
        simp only [scanCode, if_pos valid, List.map_append, run_append]
        exact ⟨_, front.append (advance.append replay)⟩
      · have word : ¬(s.mem.read64 (s.reg 10)).toNat < 128 := by
          simpa only [index, indexValue_encode, cellsPerExtendedBlob] using valid
        have pc : checked.pc = base + 24#64 := by
          rw [checkedPC, start, if_neg (by omega : n + 1 ≠ 0), if_neg word, BitVec.add_assoc]
          rfl
        obtain ⟨events, replay⟩ := exitReplay checked .cellIndex pc checkedLoaded checkedExec
        simp only [scanCode, if_neg valid, List.map_append, run_append]
        exact ⟨_, front.append replay⟩

end Crypto.KzgCellIndices.RISCV64
