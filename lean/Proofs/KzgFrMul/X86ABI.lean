import Proofs.KzgFrMul.X86ProductChain
import Proofs.KzgFrMul.X86Exit
import Proofs.HMACSHA256.X86Return
import Proofs.Poly1305.X86MacFragments

namespace Crypto.Kzg.FrMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.HMACSHA256.X86_64 (saveRegister run_save_registers popInstruction restoreSlot pop_step)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (loadWord saveWord move move_effect load_word_effect save_word_effect)

def stackSlots : List (GPR × Nat) := [(.rbx, 1), (.rbp, 1), (.r12, 2), (.r13, 2), (.rdi, 1)]
def pushCode : List Instr := stackSlots.map (fun (r, w) => ⟨.push .q (.reg r), w⟩)
def setupRegs : List Instr := move .rbx .rsi :: move .rsi .rdx :: [.r8, .r9, .r10, .r11, .r12].map clear
def entry : List Instr := pushCode ++ setupRegs

def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def writeOutput : List Instr :=
  [saveWord .rsi 0 .r8 3, saveWord .rsi 8 .r9 4, saveWord .rsi 16 .r10 4, saveWord .rsi 24 .r11 4, clearStatus]
def restore : List Instr := stackSlots.reverse.map popInstruction ++ [returnInstr]
def exit : List Instr := exitSubtract ++ exitSelect ++ writeOutput ++ restore

def program : List Instr := entry ++ (productCode 0 3 ++ correctionCode 126) ++
  (productCode 8 4 ++ correctionCode 356) ++ (productCode 16 4 ++ correctionCode 586) ++
  (productCode 24 4 ++ correctionCode 816) ++ exit

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exact_program : x86Instructions.mapM decodeChunk = some program := by decide +kernel

def pushed (s : Cpu) : Cpu := stackSlots.foldl saveRegister s

theorem stack_saves (s : Cpu) (alive : s.ms = none) : execute pushCode s = pushed s :=
  run_save_registers _ _ alive

theorem saved_state (s : Cpu) :
    (pushed s).regs.get .rsp = s.regs.get .rsp - 40#64 ∧ (pushed s).rip = s.rip + 7#64 ∧
      (pushed s).ms = s.ms ∧ ∀ r : GPR, r ≠ .rsp → (pushed s).regs.get r = s.regs.get r := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp [pushed, stackSlots, saveRegister, Regs.get_set_same, BitVec.sub_sub]
  · simp [pushed, stackSlots, saveRegister, BitVec.add_assoc]
  · intro r keep
    simp [pushed, stackSlots, saveRegister, Regs.get_set_ne, Ne.symm keep]

structure SetupResult (s out : Cpu) : Prop where
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = s.rip + 21#64
  input : out.regs.get .rdi = s.regs.get .rdi
  pair : out.regs.get .rbx = s.regs.get .rsi
  output : out.regs.get .rsi = s.regs.get .rdx
  stack : out.regs.get .rsp = s.regs.get .rsp
  reg14 : out.regs.get .r14 = s.regs.get .r14
  reg15 : out.regs.get .r15 = s.regs.get .r15
  zero : pack (limbWords out) = 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem setup_effect (s : Cpu) (live : s.ms = none) : SetupResult s (execute setupRegs s) := by
  constructor <;>
    simp (config := {decide := true}) [setupRegs, execute, move_effect, clear_effect, live,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, limbWords, pack]

structure EntryResult (s out : Cpu) : Prop where
  memory : out.mem = (pushed s).mem
  live : out.ms = none
  pc : out.rip = s.rip + 28#64
  input : out.regs.get .rdi = s.regs.get .rdi
  pair : out.regs.get .rbx = s.regs.get .rsi
  output : out.regs.get .rsi = s.regs.get .rdx
  stack : out.regs.get .rsp = s.regs.get .rsp - 40#64
  reg14 : out.regs.get .r14 = s.regs.get .r14
  reg15 : out.regs.get .r15 = s.regs.get .r15
  zero : pack (limbWords out) = 0

theorem entry_effect (s : Cpu) (live : s.ms = none) : EntryResult s (execute entry s) := by
  obtain ⟨stack, rip, liveSaved, kept⟩ := saved_state s
  have ready := setup_effect (pushed s) (liveSaved.trans live)
  have split : execute entry s = execute setupRegs (execute pushCode s) := by
    simp only [entry, execute, List.foldl_append]
  have run : execute entry s = execute setupRegs (pushed s) := by
    rw [split, stack_saves s live]
  rw [run]
  refine ⟨ready.memory, ready.live, ?_, ready.input.trans (kept .rdi (by decide)),
    ready.pair.trans (kept .rsi (by decide)), ready.output.trans (kept .rdx (by decide)), ready.stack.trans stack,
    ready.reg14.trans (kept .r14 (by decide)), ready.reg15.trans (kept .r15 (by decide)), ready.zero⟩
  rw [ready.pc, rip, BitVec.add_assoc]
  rfl

def outputAddress (s : Cpu) : Word := s.regs.get .rsi

def outMemory (s : Cpu) : Mem :=
  let target := outputAddress s
  let m0 := s.mem.writeSize .q target (s.regs.get .r8)
  let m1 := m0.writeSize .q (target + 8#64) (s.regs.get .r9)
  let m2 := m1.writeSize .q (target + 16#64) (s.regs.get .r10)
  m2.writeSize .q (target + 24#64) (s.regs.get .r11)

private theorem status_effect (s : Cpu) (live : s.ms = none) :
    X86.step clearStatus s =
      { s with
        regs := s.regs.set .rax 0#64
        rip := s.rip + 2#64
        flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } := by
  rw [clearStatus, step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

set_option maxRecDepth 8192 in
theorem write_effect (s : Cpu) (live : s.ms = none) :
    let out := execute writeOutput s
    out.mem = outMemory s ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.rip = s.rip + 17#64 ∧
      out.ms = none ∧ out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .r15 = s.regs.get .r15 ∧ out.regs.get .rax = 0 := by
  simp (config := {decide := true}) [writeOutput, execute, load_word_effect, save_word_effect, status_effect, live,
    outputAddress, outMemory, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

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
  t.regs.get .rsp = stackTop s + 48#64 ∧ t.rip = s.mem.readSize .q (stackTop s + 40#64) ∧
  t.regs.get .rdi = s.mem.readSize .q (stackTop s) ∧
  t.regs.get .r13 = s.mem.readSize .q (stackTop s + 8#64) ∧
  t.regs.get .r12 = s.mem.readSize .q (stackTop s + 16#64) ∧
  t.regs.get .rbp = s.mem.readSize .q (stackTop s + 24#64) ∧
  t.regs.get .rbx = s.mem.readSize .q (stackTop s + 32#64) ∧
  t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15 ∧
  t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rax = s.regs.get .rax

private theorem return_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.step returnInstr s =
      { s with regs := s.regs.set .rsp (s.regs.get .rsp + 8#64)
               rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  simp [returnInstr, X86.step, Cpu.stopped, live, Cpu.readMem, Cpu.setReg, Value.writeView_q, Value.trunc_q, target]

def poppedCPU (s : Cpu) : Cpu := stackSlots.reverse.foldl restoreSlot s

structure PoppedFrame (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = stackTop s + 40#64
  memory : t.mem = s.mem
  returnedRdi : t.regs.get .rdi = s.mem.readSize .q (stackTop s)
  returnedR13 : t.regs.get .r13 = s.mem.readSize .q (stackTop s + 8#64)
  returnedR12 : t.regs.get .r12 = s.mem.readSize .q (stackTop s + 16#64)
  returnedRbp : t.regs.get .rbp = s.mem.readSize .q (stackTop s + 24#64)
  returnedRbx : t.regs.get .rbx = s.mem.readSize .q (stackTop s + 32#64)
  r14 : t.regs.get .r14 = s.regs.get .r14
  r15 : t.regs.get .r15 = s.regs.get .r15
  status : t.ms = s.ms
  rax : t.regs.get .rax = s.regs.get .rax

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem popped_state (s : Cpu) : PoppedFrame s (poppedCPU s) := by
  constructor <;>
    simp (config := {decide := true}) [poppedCPU, stackSlots, restoreSlot, stackTop,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem pops_then_return (s : Cpu) (live : s.ms = none) :
    execute restore s = X86.step returnInstr (poppedCPU s) := by
  rw [restore, executeAppend, run_restores _ _ live]
  rfl

private theorem as_returned (s ready : Cpu) (frame : PoppedFrame s ready) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (stackTop s + 40#64)) = true) :
    RestoreResult s (X86.step returnInstr ready) := by
  have read : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by
    rw [frame.memory, frame.stack]
    exact target
  rw [return_effect ready (frame.status.trans live) read]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, frame.memory, frame.status.trans live, ?_⟩
  · simp only [Regs.get_set_same, frame.stack, BitVec.add_assoc, BitVec.reduceAdd]
  · simp only [frame.memory, frame.stack]
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.returnedRdi
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.returnedR13
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.returnedR12
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.returnedRbp
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.returnedRbx
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.r14
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.r15
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact frame.rax

theorem restore_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (stackTop s + 40#64)) = true) :
    RestoreResult s (execute restore s) := by
  rw [pops_then_return s live]
  exact as_returned s _ (popped_state s) live target

end Crypto.Kzg.FrMul.X86_64
