import Proofs.KzgCellIndices.RISCV64Entry
import Proofs.Poly1305.RISCV64BlocksTrace

namespace Crypto.KzgCellIndices.RISCV64

open Crypto.RISCV64
open Crypto.Reference.KzgCellIndices
open Crypto.Poly1305.RISCV64 (observations observations_append)

def fetchEvent (pc : Addr) (width : Nat) : List Access := [.fetch pc width]

def finishTrace (pc : Addr) : List (List Access) :=
  [fetchEvent pc 2, fetchEvent (pc + 2) 2]

def scanTrace (pc ptr : Addr) : List IndexBytes → List (List Access)
  | [] => finishTrace pc
  | index :: rest =>
      [[.fetch pc 4, .read ptr .double], fetchEvent (pc + 4) 4] ++
        if indexValue index < cellsPerExtendedBlob then
          [fetchEvent (pc + 8) 2, fetchEvent (pc + 10) 2, fetchEvent (pc + 12) 2] ++
            scanTrace (pc + if rest.isEmpty then 14 else 0) (ptr + 8) rest
        else finishTrace (pc + 18)

private theorem finish_observations (s : CPU) (status : Status) :
    observations ((returnCode status).map wrap) s = finishTrace s.pc := by
  rfl

private theorem check_observations (s : CPU) :
    observations ([readIndex, branchInvalid].map wrap) s =
      [[.fetch s.pc 4, .read (s.reg 10) .double], fetchEvent (s.pc + 4) 4] := by
  simp [observations, readIndex, branchInvalid, wrap, fetchEvent,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.width, Instruction.step, Op.accesses]

private theorem loop_observations (s : CPU) :
    observations ([advanceInput, decrement, branchRemaining].map wrap) s =
      [fetchEvent s.pc 2, fetchEvent (s.pc + 2) 2, fetchEvent (s.pc + 4) 2] := by
  simp [observations, advanceInput, decrement, branchRemaining, wrap, fetchEvent,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.width, Instruction.step, Op.accesses, BitVec.add_assoc]

theorem scan_observations (n : Nat) (s : CPU) (fits : n < 2 ^ 64)
    (count : s.reg 11 = BitVec.ofNat 64 n) (bound : s.reg 6 = 128) :
    let indices := inputs s.mem.read64 (s.reg 10) n
    observations ((scanCode indices).map wrap) s = scanTrace s.pc (s.reg 10) indices := by
  induction n generalizing s with
  | zero => exact finish_observations s .ok
  | succ n ih =>
      dsimp only
      rw [inputs_succ]
      let index := encodeIndex (s.mem.read64 (s.reg 10))
      let indices := inputs s.mem.read64 (s.reg 10 + 8) n
      let checked := run [readIndex, branchInvalid] s
      change observations ((scanCode (index :: indices)).map wrap) s = scanTrace s.pc (s.reg 10) (index :: indices)
      obtain ⟨checkedPC, _, checkedBound, checkedPtr, checkedCount, checkedMem, _⟩ := read_and_branch s bound
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · have word : (s.mem.read64 (s.reg 10)).toNat < 128 := by
          simpa only [index, indexValue_encode, cellsPerExtendedBlob] using valid
        simp only [scanCode, scanTrace, if_pos valid, List.map_append, observations_append, wrap_execute, check_observations]
        let next := run [advanceInput, decrement, branchRemaining] checked
        obtain ⟨nextPC, nextBound, nextPtr, nextCount, nextMem, _⟩ := advance_and_loop checked
        have changedPC : checked.pc = s.pc + 8#64 := by rw [checkedPC, if_pos word]; rfl
        have memory : next.mem = s.mem := nextMem.trans checkedMem
        have pointer : next.reg 10 = s.reg 10 + 8 := nextPtr.trans (congrArg (· + 8) checkedPtr)
        have dec : checked.reg 11 - 1#64 = BitVec.ofNat 64 n := by
          rw [checkedCount, count]
          exact (count_successor n fits).1
        have atPC : next.pc = s.pc + if indices.isEmpty then 14 else 0 := by
          rw [nextPC, changedPC]
          change s.pc + 8#64 + (if checked.reg 11 - 1#64 = 0#64 then 6 else -8) = _
          rw [dec]
          have empty : indices.isEmpty = decide (n = 0) := inputs_isEmpty _ _ _
          rw [empty]
          by_cases last : n = 0
          · simp [last, BitVec.add_assoc]
          · have nz : BitVec.ofNat 64 n ≠ 0#64 := mt (count_successor n fits).2.2.mp last
            simp [last, nz, BitVec.add_assoc]
        have sameInputs : inputs next.mem.read64 (next.reg 10) n = indices := by rw [memory, pointer]
        have tail := ih next (by omega) (nextCount.trans dec) (nextBound.trans checkedBound)
        simp only [sameInputs] at tail
        rw [loop_observations, tail, atPC, pointer, changedPC]
        simp only [BitVec.add_assoc]
        rfl
      · have word : ¬(s.mem.read64 (s.reg 10)).toNat < 128 := by
          simpa only [index, indexValue_encode, cellsPerExtendedBlob] using valid
        simp only [scanCode, scanTrace, if_neg valid, List.map_append, observations_append,
          wrap_execute, check_observations, finish_observations, checkedPC, if_neg word]

def invocationTrace (pc ptr : Addr) (indices : List IndexBytes) : List (List Access) :=
  fetchEvent pc 2 ::
    if indices.isEmpty then finishTrace (pc + 20)
    else fetchEvent (pc + 2) 4 :: scanTrace (pc + 6) ptr indices

theorem invocation_observations (s : CPU) (n : Nat) (fits : n < 2 ^ 64)
    (count : s.reg 11 = BitVec.ofNat 64 n) :
    let indices := inputs s.mem.read64 (s.reg 10) n
    observations ((invocationCode indices).map wrap) s = invocationTrace s.pc (s.reg 10) indices := by
  cases n with
  | zero =>
      change observations (([entry] ++ returnCode .ok).map wrap) s =
        fetchEvent s.pc 2 :: finishTrace (s.pc + 20)
      rw [List.map_append, observations_append, wrap_execute, finish_observations]
      have state : run [entry] s = {s with pc := s.pc + 20#64} := by
        simp [run, entry, Instruction.step, Branch.taken, show s.reg 11#5 = 0#64 from count, show s.reg 0#5 = 0#64 from reg_zero s]
      rw [state]
      rfl
  | succ n =>
      let indices := inputs s.mem.read64 (s.reg 10) (n + 1)
      have empty : indices.isEmpty = false := by simp [indices]
      dsimp only
      change observations ((invocationCode indices).map wrap) s = invocationTrace s.pc (s.reg 10) indices
      simp only [invocationCode, invocationTrace, empty, Bool.false_eq_true, if_false]
      change observations (([entry, limit] ++ scanCode indices).map wrap) s =
        fetchEvent s.pc 2 :: fetchEvent (s.pc + 2) 4 :: scanTrace (s.pc + 6) (s.reg 10) indices
      rw [List.map_append, observations_append, wrap_execute]
      have nonempty : s.reg 11#5 ≠ 0#64 := by rw [show s.reg 11#5 = _ from count]; exact (count_successor n fits).2.1
      have after : run [entry, limit] s = ((s.advance 2).advance 4).put 6#5 128#64 := by
        simp [run, entry, limit, Instruction.step, Branch.taken, nonempty, show s.reg 0#5 = 0#64 from reg_zero s]
      have front : observations ([entry, limit].map wrap) s =
          [fetchEvent s.pc 2, fetchEvent (s.pc + 2) 4] := by
        simp [observations, entry, limit, wrap, fetchEvent, Crypto.Poly1305.RISCV64.Op.accesses,
          Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
          Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Instruction.observations,
          Crypto.HMACSHA256.RISCV64.Op.width, Op.accesses, Branch.taken, nonempty,
          show s.reg 0#5 = 0#64 from reg_zero s]
      let prepared := run [entry, limit] s
      have sameInputs : inputs prepared.mem.read64 (prepared.reg 10) (n + 1) = indices := by
        rw [show prepared = _ from after]
        simp [indices]
      have counted : prepared.reg 11 = BitVec.ofNat 64 (n + 1) := by
        rw [show prepared = _ from after]
        simpa using count
      have threshold : prepared.reg 6 = 128 := by rw [show prepared = _ from after]; simp
      have tail := scan_observations (n + 1) prepared fits counted threshold
      simp only [sameInputs] at tail
      rw [front, tail, show prepared = _ from after]
      simp [fetchEvent, BitVec.add_assoc]


theorem pointer_observations (s : CPU) :
    let indices := inputs s.mem.read64 (s.reg 10) (loadedCount s).toNat
    observations ((pointerCode indices).map wrap) s =
      [.fetch s.pc 2, .read (s.reg 11) .double] :: invocationTrace (s.pc + 2) (s.reg 10) indices := by
  let next := afterCount s
  have nextMem : next.mem = s.mem := rfl
  have nextPtr : next.reg 10 = s.reg 10 := by simp [next, afterCount]
  have nextPC : next.pc = s.pc + 2 := rfl
  have nextCount : next.reg 11 = BitVec.ofNat 64 (loadedCount s).toNat := by simp [next, afterCount]
  have tail := invocation_observations next _ (loadedCount s).isLt nextCount
  simp only [nextMem, nextPtr, nextPC] at tail
  let indices := inputs s.mem.read64 (s.reg 10) (loadedCount s).toNat
  change observations (([loadCount] ++ invocationCode indices).map wrap) s = _
  rw [List.map_append, observations_append, wrap_execute, count_effect]
  rw [show afterCount s = next from rfl, tail]
  simp [observations, loadCount, wrap, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Instruction.observations, Op.accesses]

end Crypto.KzgCellIndices.RISCV64
