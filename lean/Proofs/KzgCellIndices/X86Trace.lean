import Proofs.KzgCellIndices.X86Entry
import Proofs.Poly1305.X86TraceFragment

namespace Crypto.KzgCellIndices.X86_64

open X86
open Crypto.Reference.KzgCellIndices
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (observations observations_append localAccesses)
open Crypto.X86_64 (Event)

def finishTrace (pc sp : Val) (status : Status) : List Event :=
  [(pc, ⟨.mov .d (.reg .rax) (.imm (BitVec.ofNat 64 status.number)), 5⟩, []),
   (pc + 5, ⟨.ret, 1⟩, [⟨false, sp, 8⟩])]

def scanTrace (pc ptr sp : Val) : List IndexBytes → List Event
  | [] => finishTrace pc sp .ok
  | index :: rest =>
      [(pc, compareIndex, [⟨false, ptr, 8⟩]), (pc + 7, invalidJump, [])] ++
        if indexValue index < cellsPerExtendedBlob then
          [(pc + 9, advanceInput, []), (pc + 13, decrement, []), (pc + 17, repeatJump, [])] ++
            scanTrace (pc + if rest.isEmpty then 19 else 0) (ptr + 8) sp rest
        else finishTrace (pc + 25) sp .cellIndex

private theorem finish_observes (s : Cpu) (status : Status) (live : s.ms = none) :
    observations (finish status) s = finishTrace s.rip (s.regs.get .rsp) status := by
  cases status <;> simp [observations, finish, returnCode, finishTrace, Status.number,
    X86.step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand,
    Value.writeView, wellFormed2, Operand.isMem, localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Regs.get_set_ne]

private theorem compare_observes (s : Cpu) (live : s.ms = none) :
    observations [compareIndex, invalidJump] s =
      [(s.rip, compareIndex, [⟨false, s.regs.get .rdi, 8⟩]), (s.rip + 7, invalidJump, [])] := by
  simp only [observations, compare_step s live]
  simp [compareIndex, invalidJump, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

private theorem latch_observes (s : Cpu) (live : s.ms = none) :
    observations [advanceInput, decrement, repeatJump] s =
      [(s.rip, advanceInput, []), (s.rip + 4, decrement, []), (s.rip + 8, repeatJump, [])] := by
  have moved := advance_step s live
  let first := step advanceInput s
  have firstLive : first.ms = none := by rw [show first = _ from moved]; exact live
  have counted := decrement_step first firstLive
  change (s.rip, advanceInput, _) :: (first.rip, decrement, _) ::
    [((step decrement first).rip, repeatJump, _)] = _
  rw [counted, show first = _ from moved]
  simp [advanceInput, decrement, repeatJump, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, BitVec.add_assoc]

theorem scan_observes (base : Val) (n : Nat) (s : Cpu) (fits : n < 2 ^ 64)
    (count : s.regs.get .rsi = BitVec.ofNat 64 n) (live : s.ms = none)
    (pc : s.rip = base + (if n = 0 then 24 else 5))
    (loopTarget : canonical (base + 5#64) = true)
    (errorTarget : canonical (base + 30#64) = true) :
    let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi) n
    observations (scanCode indices) s = scanTrace s.rip (s.regs.get .rdi) (s.regs.get .rsp) indices := by
  induction n generalizing s with
  | zero => exact finish_observes s .ok live
  | succ n ih =>
      dsimp only
      rw [inputs_succ]
      let word := s.mem.readSize .q (s.regs.get .rdi)
      let index := encodeIndex word
      let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi + 8) n
      let mid := execute [compareIndex, invalidJump] s
      have atBody : s.rip = base + 5#64 := by simpa using pc
      have shape : mid = {s with flags := Flags.sub .q word 128#64 s.flags
                                 rip := s.rip + if word.toNat < 128 then 9 else 25} :=
        compare_and_branch s live (by rw [atBody, BitVec.add_assoc]; exact errorTarget)
      have midLive : mid.ms = none := by rw [shape]; exact live
      change observations (scanCode (index :: indices)) s =
        scanTrace s.rip (s.regs.get .rdi) (s.regs.get .rsp) (index :: indices)
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · have yes : word.toNat < 128 := by simpa [index, cellsPerExtendedBlob] using valid
        have localPC : mid.rip = s.rip + 9#64 := by rw [shape, if_pos yes]; rfl
        have midPC : mid.rip = base + 14#64 := by rw [localPC, atBody, BitVec.add_assoc]; rfl
        simp only [scanCode, scanTrace, if_pos valid, observations_append, compare_observes _ live]
        let next := execute [advanceInput, decrement, repeatJump] mid
        obtain ⟨moved, regs, mem, nextLive⟩ := advance_and_loop mid midLive
          (by rw [midPC, BitVec.add_assoc]; exact loopTarget)
        have memory : next.mem = s.mem := by rw [mem, shape]
        have stack : next.regs.get .rsp = s.regs.get .rsp := by
          rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rsp),
            Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp), shape]
        have ptr : next.regs.get .rdi = s.regs.get .rdi + 8#64 := by
          rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rdi), Regs.get_set_same, shape]
        have dec : mid.regs.get .rsi - 1#64 = BitVec.ofNat 64 n := by
          rw [shape, count]
          exact (count_successor n fits).1
        have nextCount : next.regs.get .rsi = BitVec.ofNat 64 n := by
          rw [regs, Regs.get_set_same, dec]
        have nextPC : next.rip = base + (if n = 0 then 24 else 5) := by
          rw [moved, midPC, dec]
          by_cases last : n = 0
          · simp [last, BitVec.add_assoc]
          · have nz : BitVec.ofNat 64 n ≠ 0#64 := mt (count_successor n fits).2.2.mp last
            simp [last, nz, BitVec.add_assoc]
        have nextLocal : next.rip = s.rip + (if indices.isEmpty then 19 else 0) := by
          rw [nextPC, atBody, show indices.isEmpty = decide (n = 0) from inputs_isEmpty _ _ _]
          by_cases last : n = 0 <;> simp [last, BitVec.add_assoc]
        have inputsSame : inputs (next.mem.readSize .q) (next.regs.get .rdi) n = indices := by rw [memory, ptr]; rfl
        have tail := ih next (by omega) nextCount nextLive nextPC
        simp only [inputsSame] at tail
        rw [latch_observes mid midLive, tail, localPC, nextLocal, ptr, stack]
        simp only [BitVec.add_assoc]
        rfl
      · have no : ¬word.toNat < 128 := by simpa [index, cellsPerExtendedBlob] using valid
        have localPC : mid.rip = s.rip + 25#64 := by rw [shape, if_neg no]; rfl
        have stack : mid.regs.get .rsp = s.regs.get .rsp := by rw [shape]
        simp only [scanCode, scanTrace, if_neg valid, observations_append, compare_observes _ live]
        change _ ++ observations (finish .cellIndex) mid = _
        rw [finish_observes mid .cellIndex midLive, localPC, stack]
        rfl

def invocationTrace (pc ptr sp : Val) (indices : List IndexBytes) : List Event :=
  [(pc, emptyTest, []), (pc + 3, emptyJump, [])] ++
    scanTrace (pc + if indices.isEmpty then 24 else 5) ptr sp indices

theorem invocation_observes (base : Val) (n : Nat) (s : Cpu) (entry : s.rip = base)
    (fits : n < 2 ^ 64) (count : s.regs.get .rsi = BitVec.ofNat 64 n) (live : s.ms = none)
    (loopTarget : canonical (base + 5#64) = true) (successTarget : canonical (base + 24#64) = true)
    (errorTarget : canonical (base + 30#64) = true) :
    let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi) n
    observations (invocationCode indices) s = invocationTrace s.rip (s.regs.get .rdi) (s.regs.get .rsp) indices := by
  dsimp only
  let after := execute [emptyTest, emptyJump] s
  let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi) n
  obtain ⟨regs, memory, afterLive, pc⟩ := empty_branch s live (by rwa [entry])
  have front : observations [emptyTest, emptyJump] s = [(s.rip, emptyTest, []), (s.rip + 3, emptyJump, [])] := by
    simp only [observations, emptyTest, emptyJump]
    rw [step_test_reg_reg .q .rsi .rsi live]
    rfl
  have empty : indices.isEmpty = decide (n = 0) := inputs_isEmpty _ _ _
  have afterPC : after.rip = s.rip + (if indices.isEmpty then 24 else 5) := by
    rw [pc, count, empty]
    by_cases last : n = 0
    · subst n; rfl
    · have nz : BitVec.ofNat 64 n ≠ 0#64 := by
        intro zero
        have nat := congrArg BitVec.toNat zero
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, BitVec.toNat_zero] at nat
        exact last nat
      simp [last, nz]
  have staticPC : after.rip = base + (if n = 0 then 24 else 5) := by
    rw [afterPC, entry, empty]
    by_cases last : n = 0 <;> simp [last]
  have afterCount : after.regs.get .rsi = BitVec.ofNat 64 n := by rwa [regs]
  have sameInputs : inputs (after.mem.readSize .q) (after.regs.get .rdi) n = indices := by rw [memory, regs]
  have tail := scan_observes base n after fits afterCount afterLive staticPC loopTarget errorTarget
  simp only [sameInputs] at tail
  change observations (invocationCode indices) s = _
  simp only [invocationCode, invocationTrace, observations_append, front]
  change _ ++ observations (scanCode indices) after = _
  have afterRegs : after.regs = s.regs := regs
  rw [tail, afterPC, afterRegs]


theorem pointer_observes (base : Val) (s : Cpu) (entry : s.rip = base) (live : s.ms = none)
    (loopTarget : canonical (base + 8#64) = true) (successTarget : canonical (base + 27#64) = true)
    (errorTarget : canonical (base + 33#64) = true) :
    let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi) (loadedCount s).toNat
    observations (pointerCode indices) s =
      (s.rip, loadCount, [⟨false, s.regs.get .rsi, 8⟩]) ::
        invocationTrace (s.rip + 3) (s.regs.get .rdi) (s.regs.get .rsp) indices := by
  let next := afterCount s
  have nextPtr : next.regs.get .rdi = s.regs.get .rdi := by simp [next, afterCount, Regs.get_set_ne]
  have nextRsp : next.regs.get .rsp = s.regs.get .rsp := by simp [next, afterCount, Regs.get_set_ne]
  have nextMem : next.mem = s.mem := rfl
  have nextPC : next.rip = base + 3#64 := by change s.rip + 3#64 = _; rw [entry]
  have nextCount : next.regs.get .rsi = BitVec.ofNat 64 (loadedCount s).toNat := by
    simp [next, afterCount]
  have tail := invocation_observes (base + 3#64) _ next nextPC (loadedCount s).isLt nextCount live
    (by rw [BitVec.add_assoc]; exact loopTarget) (by rw [BitVec.add_assoc]; exact successTarget)
    (by rw [BitVec.add_assoc]; exact errorTarget)
  simp only [nextMem, nextPtr, nextRsp, show next.rip = s.rip + 3 from rfl] at tail
  change (s.rip, loadCount, (localAccesses s loadCount).getD []) ::
    observations (invocationCode _) (X86.step loadCount s) = _
  rw [count_accesses, count_effect s live, show afterCount s = next from rfl, tail]
  rfl

end Crypto.KzgCellIndices.X86_64
