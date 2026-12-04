import Proofs.KzgCellIndices.X86Latch

namespace Crypto.KzgCellIndices.X86_64

open X86
open Crypto.Reference.KzgCellIndices
open Crypto.ChaCha20.X86_64 (execute)
private theorem execute_append (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp [execute, List.foldl_append]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def finish (status : Status) : List Instr := returnCode (BitVec.ofNat 64 status.number)

def scanCode : List IndexBytes → List Instr
  | [] => finish .ok
  | index :: rest =>
      [compareIndex, invalidJump] ++
        if indexValue index < cellsPerExtendedBlob then
          [advanceInput, decrement, repeatJump] ++ scanCode rest
        else finish .cellIndex

def invocationCode (indices : List IndexBytes) : List Instr :=
  [emptyTest, emptyJump] ++ scanCode indices

theorem scan_bound (indices : List IndexBytes) :
    (scanCode indices).length ≤ 5 * indices.length + 2 := by
  induction indices with
  | nil => decide
  | cons index rest ih =>
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · simp [scanCode, valid]
        omega
      · simp [scanCode, finish, returnCode, valid]
        omega

theorem invocation_bound (indices : List IndexBytes) :
    (invocationCode indices).length ≤ 5 * indices.length + 4 := by
  have bound := scan_bound indices
  simp only [invocationCode, List.length_append, List.length_cons, List.length_nil]
  omega

structure Outcome (s out : Cpu) (status : Status) : Prop where
  value : out.regs.get .rax = BitVec.ofNat 64 status.number
  returnTo : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  memory : out.mem = s.mem
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  running : out.ms = none

theorem finish_outcome (s : Cpu) (status : Status) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    Outcome s (execute (finish status) s) status := by
  let result := BitVec.ofNat 64 status.number
  let mid := step ⟨.mov .d (.reg .rax) (.imm result), 5⟩ s
  have mov : mid = {s with regs := s.regs.set .rax result, rip := s.rip + 5#64} := by
    cases status <;> simp [mid, result, Status.number, step, Cpu.stopped, live, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, wellFormed2, Operand.isMem]
    congr 1 <;> decide +kernel
  have midLive : mid.ms = none := by rw [mov]; exact live
  have stack : mid.regs.get .rsp = s.regs.get .rsp := by
    rw [mov]; exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)
  have canReturn : canonical (mid.readMem .q (mid.regs.get .rsp)) = true := by
    change canonical (mid.mem.readSize .q (mid.regs.get .rsp)) = true
    rw [stack, mov]
    exact target
  change Outcome s (step ⟨.ret, 1⟩ mid) status
  rw [step_ret_taken midLive canReturn]
  have midRax : mid.regs.get .rax = result := by rw [mov]; change (s.regs.set .rax result).get .rax = result; exact Regs.get_set_same _ _ _
  constructor
  · rw [Cpu.setReg, Value.writeView_q]
    exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rax)).trans midRax
  · change mid.mem.readSize .q (mid.regs.get .rsp) = _
    rw [stack, mov]
  · rw [mov]
    rfl
  · rw [Cpu.setReg, Value.writeView_q]
    exact congrArg (· + 8#64) stack
  · exact midLive

theorem Outcome.prepend {s next out : Cpu} {status : Status}
    (tail : Outcome next out status)
    (stack : next.regs.get .rsp = s.regs.get .rsp) (memory : next.mem = s.mem) :
    Outcome s out status :=
  ⟨tail.value, by rw [tail.returnTo, stack, memory], tail.memory.trans memory,
    tail.stack.trans (congrArg (· + 8#64) stack), tail.running⟩

attribute [local irreducible] execute

theorem scan_outcome (base : Val) (n : Nat) (s : Cpu) (fits : n < 2 ^ 64)
    (count : s.regs.get .rsi = BitVec.ofNat 64 n) (live : s.ms = none)
    (pc : s.rip = base + (if n = 0 then 24 else 5))
    (loopTarget : canonical (base + 5#64) = true)
    (errorTarget : canonical (base + 30#64) = true)
    (returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi) n
    Outcome s (execute (scanCode indices) s) (check indices) := by
  induction n generalizing s with
  | zero => exact finish_outcome s .ok live returnTarget
  | succ n ih =>
      dsimp only
      rw [inputs_succ]
      let regIndex := s.mem.readSize .q (s.regs.get .rdi)
      let index := encodeIndex regIndex
      let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi + 8) n
      let mid := execute [compareIndex, invalidJump] s
      have midShape : mid = {s with
        flags := Flags.sub .q regIndex 128#64 s.flags
        rip := s.rip + if regIndex.toNat < 128 then 9 else 25} :=
        compare_and_branch s live (by
          rw [pc, if_neg (by omega : n + 1 ≠ 0), BitVec.add_assoc]
          exact errorTarget)
      change Outcome s (execute (scanCode (index :: indices)) s) (check (index :: indices))
      have midLive : mid.ms = none := by rw [midShape]; exact live
      have midReturn : canonical (mid.mem.readSize .q (mid.regs.get .rsp)) = true := by
        rw [midShape]; exact returnTarget
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · rw [check_cons_valid indices valid]
        simp only [scanCode, if_pos valid, execute_append]
        have word : regIndex.toNat < 128 := by simpa [index, cellsPerExtendedBlob] using valid
        have midPC : mid.rip = base + 14#64 := by
          rw [midShape, pc, if_pos word, if_neg (by omega : n + 1 ≠ 0), BitVec.add_assoc]
          rfl
        let next := execute [advanceInput, decrement, repeatJump] mid
        obtain ⟨nextPC, regs, mem, nextLive⟩ := advance_and_loop mid midLive (by
          rw [midPC, BitVec.add_assoc]
          exact loopTarget)
        have memory : next.mem = s.mem := by rw [mem, midShape]
        have stack : next.regs.get .rsp = s.regs.get .rsp := by
          rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rsp),
            Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp), midShape]
        have pointer : next.regs.get .rdi = s.regs.get .rdi + 8#64 := by
          rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rdi), Regs.get_set_same, midShape]
        have dec : mid.regs.get .rsi - 1#64 = BitVec.ofNat 64 n := by
          rw [midShape, count]
          exact (count_successor n fits).1
        have nextCount : next.regs.get .rsi = BitVec.ofNat 64 n := by
          rw [regs, Regs.get_set_same, dec]
        have nextEntry : next.rip = base + (if n = 0 then 24 else 5) := by
          rw [nextPC, midPC, dec]
          by_cases last : n = 0
          · simp [last, BitVec.add_assoc]
          · have nz : BitVec.ofNat 64 n ≠ 0#64 := mt (count_successor n fits).2.2.mp last
            simp [last, nz, BitVec.add_assoc]
        have restInput : inputs (next.mem.readSize .q) (next.regs.get .rdi) n = indices := by rw [memory, pointer]; rfl
        have nextReturn : canonical (next.mem.readSize .q (next.regs.get .rsp)) = true := by rwa [memory, stack]
        have tail := ih next (by omega) nextCount nextLive nextEntry nextReturn
        simp only [restInput] at tail
        exact tail.prepend stack memory
      · rw [check_cons_invalid indices (Nat.le_of_not_gt valid)]
        simp only [scanCode, if_neg valid, execute_append]
        exact (finish_outcome mid .cellIndex midLive midReturn).prepend (by rw [midShape]) (by rw [midShape])

end Crypto.KzgCellIndices.X86_64
