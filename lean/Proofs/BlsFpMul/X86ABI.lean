import Proofs.BlsFpMul.X86Exit
import Proofs.HMACSHA256.X86Return
import Proofs.Poly1305.X86MacFragments

namespace Crypto.BlsFpMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.HMACSHA256.X86_64 (saveRegister run_save_registers popInstruction restoreSlot pop_step)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (loadWord saveWord move move_effect load_word_effect save_word_effect)

open Crypto.Kzg.FrMul (pack)
open Crypto.Kzg.FrMul.X86_64 (clear clear_effect)

def pushCode : List Instr := stackSlots.map (fun (r, w) => ⟨.push .q (.reg r), w⟩)
def setupRegs : List Instr := move .rbx .rdx :: [.r8, .r9, .r10, .r11, .r12, .r13, .r14].map clear

theorem enter_parts : enter = pushCode ++ setupRegs := rfl

def pushed (s : Cpu) : Cpu := stackSlots.foldl saveRegister s

theorem stack_saves (s : Cpu) (alive : s.ms = none) : execute pushCode s = pushed s :=
  run_save_registers _ _ alive

set_option maxHeartbeats 6000000 in
theorem saved_state (s : Cpu) :
    (pushed s).regs.get .rsp = s.regs.get .rsp - 56#64 ∧ (pushed s).rip = s.rip + 11#64 ∧
      (pushed s).ms = s.ms ∧ ∀ r : GPR, r ≠ .rsp → (pushed s).regs.get r = s.regs.get r := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp [pushed, stackSlots, saveRegister, Regs.get_set_same, BitVec.sub_sub]
  · simp [pushed, stackSlots, saveRegister, BitVec.add_assoc]
  · intro r keep
    simp [pushed, stackSlots, saveRegister, Regs.get_set_ne, Ne.symm keep]

structure SetupResult (s out : Cpu) : Prop where
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = s.rip + 24#64
  input : out.regs.get .rsi = s.regs.get .rsi
  pair : out.regs.get .rbx = s.regs.get .rdx
  output : out.regs.get .rdi = s.regs.get .rdi
  stack : out.regs.get .rsp = s.regs.get .rsp
  zero : pack (accumulatorWords out) = 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem setup_effect (s : Cpu) (live : s.ms = none) : SetupResult s (execute setupRegs s) := by
  constructor <;>
    simp (config := {decide := true}) [setupRegs, execute, move_effect, clear_effect, live,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, accumulatorWords, modulusRemainder, pack]

structure EntryResult (s out : Cpu) : Prop where
  memory : out.mem = (pushed s).mem
  live : out.ms = none
  pc : out.rip = s.rip + 35#64
  input : out.regs.get .rsi = s.regs.get .rsi
  pair : out.regs.get .rbx = s.regs.get .rdx
  output : out.regs.get .rdi = s.regs.get .rdi
  stack : out.regs.get .rsp = s.regs.get .rsp - 56#64
  zero : pack (accumulatorWords out) = 0

theorem entry_effect (s : Cpu) (live : s.ms = none) : EntryResult s (execute enter s) := by
  obtain ⟨stack, rip, liveSaved, kept⟩ := saved_state s
  have ready := setup_effect (pushed s) (liveSaved.trans live)
  have split : execute enter s = execute setupRegs (execute pushCode s) := by
    simp only [enter_parts, execute, List.foldl_append]
  have run : execute enter s = execute setupRegs (pushed s) := by
    rw [split, stack_saves s live]
  rw [run]
  refine ⟨ready.memory, ready.live, ?_, ready.input.trans (kept .rsi (by decide)),
    ready.pair.trans (kept .rdx (by decide)), ready.output.trans (kept .rdi (by decide)), ready.stack.trans stack,
    ready.zero⟩
  rw [ready.pc, rip, BitVec.add_assoc]
  rfl

def outputAddress (s : Cpu) : Word := s.mem.readSize .q (s.regs.get .rsp)

def writeWords (m : Mem) (target : Word) (value : Crypto.BlsFpNeg.Words) : Mem :=
  let m0 := m.writeSize .q target value.w0
  let m1 := m0.writeSize .q (target + 8#64) value.w1
  let m2 := m1.writeSize .q (target + 16#64) value.w2
  let m3 := m2.writeSize .q (target + 24#64) value.w3
  let m4 := m3.writeSize .q (target + 32#64) value.w4
  m4.writeSize .q (target + 40#64) value.w5

private theorem stores_shape : stores = [loadWord .rdi .rsp 0 4,
  saveWord .rdi 0 .r8 3, saveWord .rdi 8 .r9 4, saveWord .rdi 16 .r10 4,
  saveWord .rdi 24 .r11 4, saveWord .rdi 32 .r12 4, saveWord .rdi 40 .r13 4] := rfl

set_option maxRecDepth 8192 in
theorem write_effect (s : Cpu) (live : s.ms = none) :
    let out := execute stores s
    out.mem = writeWords s.mem (outputAddress s) (accumWords s) ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.rip = s.rip + 27#64 ∧ out.ms = none := by
  simp (config := {decide := true}) [stores_shape, execute, load_word_effect, save_word_effect, live,
    outputAddress, writeWords, accumWords, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem executeAppend (a b : List Instr) (s : Cpu) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

private theorem run_restores (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    execute (slots.map popInstruction) s = slots.foldl restoreSlot s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons, List.foldl_cons, execute, pop_step _ _ live]
    exact ih (restoreSlot s slot) live

def stackTop (s : Cpu) := s.regs.get .rsp

def RestoreResult (s t : Cpu) : Prop :=
  t.regs.get .rsp = stackTop s + 64#64 ∧ t.rip = s.mem.readSize .q (stackTop s + 56#64) ∧
  t.regs.get .rdi = s.mem.readSize .q (stackTop s) ∧
  t.regs.get .r13 = s.mem.readSize .q (stackTop s + 24#64) ∧
  t.regs.get .r12 = s.mem.readSize .q (stackTop s + 32#64) ∧
  t.regs.get .rbp = s.mem.readSize .q (stackTop s + 40#64) ∧
  t.regs.get .rbx = s.mem.readSize .q (stackTop s + 48#64) ∧
  t.regs.get .r14 = s.mem.readSize .q (stackTop s + 16#64) ∧
  t.regs.get .r15 = s.mem.readSize .q (stackTop s + 8#64) ∧
  t.mem = s.mem ∧ t.ms = none

private theorem return_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.step returnInstr s =
      { s with regs := s.regs.set .rsp (s.regs.get .rsp + 8#64)
               rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  simp [returnInstr, X86.step, Cpu.stopped, live, Cpu.readMem, Cpu.setReg, Value.writeView_q, Value.trunc_q, target]

def poppedCPU (s : Cpu) : Cpu := stackSlots.reverse.foldl restoreSlot s

structure PoppedFrame (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = stackTop s + 56#64
  memory : t.mem = s.mem
  returnedRdi : t.regs.get .rdi = s.mem.readSize .q (stackTop s)
  returnedR13 : t.regs.get .r13 = s.mem.readSize .q (stackTop s + 24#64)
  returnedR12 : t.regs.get .r12 = s.mem.readSize .q (stackTop s + 32#64)
  returnedRbp : t.regs.get .rbp = s.mem.readSize .q (stackTop s + 40#64)
  returnedRbx : t.regs.get .rbx = s.mem.readSize .q (stackTop s + 48#64)
  r14 : t.regs.get .r14 = s.mem.readSize .q (stackTop s + 16#64)
  r15 : t.regs.get .r15 = s.mem.readSize .q (stackTop s + 8#64)
  status : t.ms = s.ms

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem popped_state (s : Cpu) : PoppedFrame s (poppedCPU s) := by
  constructor <;>
    simp (config := {decide := true}) [poppedCPU, stackSlots, restoreSlot, stackTop,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem pops_then_return (s : Cpu) (live : s.ms = none) :
    execute leave s = X86.step returnInstr (poppedCPU s) := by
  have shape : leave = stackSlots.reverse.map popInstruction ++ [returnInstr] := rfl
  rw [shape, executeAppend, run_restores _ _ live]
  rfl

private theorem as_returned (s ready : Cpu) (frame : PoppedFrame s ready) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (stackTop s + 56#64)) = true) :
    RestoreResult s (X86.step returnInstr ready) := by
  have read : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by
    rw [frame.memory, frame.stack]
    exact target
  rw [return_effect ready (frame.status.trans live) read]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, frame.memory, frame.status.trans live⟩
  · simp only [Regs.get_set_same, frame.stack, BitVec.add_assoc, BitVec.reduceAdd]
  · simp only [frame.memory, frame.stack]
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.returnedRdi
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.returnedR13
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.returnedR12
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.returnedRbp
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.returnedRbx
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.r14
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.r15

theorem restore_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (stackTop s + 56#64)) = true) :
    RestoreResult s (execute leave s) := by
  rw [pops_then_return s live]
  exact as_returned s _ (popped_state s) live target

end Crypto.BlsFpMul.X86_64
