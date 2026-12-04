import Proofs.KzgCellIndices.ARM64Loop
import Proofs.KzgCellIndices.Fragments

namespace Crypto.KzgCellIndices.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Address)
open Crypto.Reference.KzgCellIndices
open Crypto.Poly1305.ARM64 (Replay fragment_replay)

private theorem exitReplay {base : Address} (s : Arm64.State) (status : Status)
    (pc : s.pc = base + (if status = .ok then 24 else 32))
    (loaded : (image base).CodeLoaded s.mem) (running : s.status = .Running) :
    ∃ events, Replay (image base) s (finish status) events (runDecoded (finish status) s) := by
  have done := (finish_outcome s status).running.trans running
  cases status with
  | ok => exact fragment_replay fragments_checked.2.2.2.1 (by exact pc) loaded done
  | cellIndex => exact fragment_replay fragments_checked.2.2.2.2 (by exact pc) loaded done

theorem scan_replay {base : Address} (n : Nat) (s : Arm64.State)
    (start : s.pc = base + (if n = 0 then 24 else 4))
    (fits : n < 2 ^ 64) (count : s.readReg64 .x1 = BitVec.ofNat 64 n)
    (loaded : (image base).CodeLoaded s.mem) (running : s.status = .Running)
    (reads : ∀ j < n, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true) :
    let indices := inputs s.mem.read64 (s.readReg64 .x0) n
    ∃ events, Replay (image base) s (scanCode indices) events (runDecoded (scanCode indices) s) := by
  induction n generalizing s with
  | zero => exact exitReplay s .ok (by exact start) loaded running
  | succ n rest =>
      dsimp only
      rw [inputs_succ]
      let index := encodeIndex (s.mem.read64 (s.readReg64 .x0))
      let indices := inputs s.mem.read64 (s.readReg64 .x0 + 8) n
      let checked := runDecoded [readIndex, compareIndex, branchInvalid] s
      change ∃ events, Replay (image base) s (scanCode (index :: indices))
        events (runDecoded (scanCode (index :: indices)) s)
      have source : s.mem.canRead (s.readReg64 .x0) 8 = true := by
        have atZero := reads 0 (by omega)
        change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true at atZero
        simpa only [BitVec.add_zero] using atZero
      obtain ⟨checkedFrame, checkedPtr, checkedCount, checkedPC⟩ := read_and_branch s source
      have checkedLive := checkedFrame.2.2.2.trans running
      have checkedCode : (image base).CodeLoaded checked.mem := by rwa [checkedFrame.1]
      obtain ⟨_, first⟩ := fragment_replay fragments_checked.2.1 (by exact start) loaded checkedLive
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · have word : (s.mem.read64 (s.readReg64 .x0)).toNat < 128 := by
          simpa only [index, indexValue_encode, cellsPerExtendedBlob] using valid
        have pc : checked.pc = base + 16#64 := by
          rw [checkedPC, start, if_neg (by omega : n + 1 ≠ 0), if_pos word, BitVec.add_assoc]
          rfl
        let next := runDecoded [decrement, branchRemaining] checked
        obtain ⟨nextFrame, nextPtr, nextCount⟩ := advance_and_loop checked
        have nextLive := nextFrame.2.2.2.trans checkedLive
        obtain ⟨_, advance⟩ := fragment_replay fragments_checked.2.2.1 pc checkedCode nextLive
        have memory : next.mem = s.mem := nextFrame.1.trans checkedFrame.1
        have pointer : next.readReg64 .x0 = s.readReg64 .x0 + 8 := nextPtr.trans checkedPtr
        have dec : next.readReg64 .x1 = BitVec.ofNat 64 n := by
          rw [nextCount, checkedCount, count]
          exact (count_successor n fits).1
        have nextPC : next.pc = base + (if n = 0 then 24 else 4) := by
          dsimp only [next]
          rw [decrement_effect]
          change checked.pc + (if checked.readReg64 .x1 - 1#64 = 0#64 then 8 else -12) = _
          rw [pc, checkedCount, count, (count_successor n fits).1]
          by_cases last : n = 0
          · simp [last, BitVec.add_assoc]
          · have nz : BitVec.ofNat 64 n ≠ 0#64 := mt (count_successor n fits).2.2.mp last
            simp [last, nz, BitVec.add_assoc]
        have nextLoaded : (image base).CodeLoaded next.mem := by rwa [memory]
        have nextReads : ∀ j < n, next.mem.canRead (next.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true := by
          intro j fit
          rw [memory, pointer, BitVec.add_assoc]
          change s.mem.canRead (s.readReg64 .x0 + (8#64 + BitVec.ofNat 64 (8 * j))) 8 = true
          rw [← BitVec.ofNat_add]
          simpa only [Nat.mul_add, Nat.mul_one, Nat.add_comm] using reads (j + 1) (by omega)
        obtain ⟨_, replay⟩ := rest next nextPC (by omega) dec nextLoaded nextLive nextReads
        have sameInputs : inputs next.mem.read64 (next.readReg64 .x0) n = indices := by
          rw [memory, pointer]
        simp only [sameInputs] at replay
        simp only [scanCode, if_pos valid, run_append]
        exact ⟨_, first.append (advance.append replay)⟩
      · have word : ¬(s.mem.read64 (s.readReg64 .x0)).toNat < 128 := by
          simpa only [index, indexValue_encode, cellsPerExtendedBlob] using valid
        have pc : checked.pc = base + 32#64 := by
          rw [checkedPC, start, if_neg (by omega : n + 1 ≠ 0), if_neg word, BitVec.add_assoc]
          rfl
        obtain ⟨_, replay⟩ := exitReplay checked .cellIndex pc checkedCode checkedLive
        simp only [scanCode, if_neg valid, run_append]
        exact ⟨_, first.append replay⟩

end Crypto.KzgCellIndices.ARM64
