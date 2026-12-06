import Proofs.P256ModMul.X86Loop
import Proofs.P256ModMul.X86Exit
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.HMACSHA256.X86Return

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers popInstruction
  returnSlots restoreSlot pop_step pushedMemory frame_saved_memory)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (move move_effect save_word_effect)
open Crypto.Kzg.FrMul (pack)
open Crypto.Kzg.FrMul.X86_64 (clear clear_effect pushInstruction limbWords)

def pushCode : List Instr := saveSlots.map pushInstruction

def setup : List Instr := move .rbx .rdx :: ([.r8, .r9, .r10, .r11, .r12] : List GPR).map clear

theorem entry_shape : entry = pushCode ++ setup := rfl

private def pushed (s : Cpu) : Cpu := saveSlots.foldl saveRegister s

theorem pushed_memory (s : Cpu) : (pushed s).mem = pushedMemory s 6 :=
  frame_saved_memory .entry s

private theorem saved_state (s : Cpu) :
    (pushed s).regs.get .rsp = s.regs.get .rsp - 48#64 ∧ (pushed s).rip = s.rip + 10#64 ∧
      (pushed s).ms = s.ms ∧ ∀ r : GPR, r ≠ .rsp → (pushed s).regs.get r = s.regs.get r := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp [pushed, saveSlots, saveRegister, Regs.get_set_same, BitVec.sub_sub]
  · simp [pushed, saveSlots, saveRegister, BitVec.add_assoc]
  · intro r keep
    simp [pushed, saveSlots, saveRegister, Regs.get_set_ne, Ne.symm keep]

structure SetupResult (s out : Cpu) : Prop where
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = s.rip + 18#64
  input : out.regs.get .rsi = s.regs.get .rsi
  pair : out.regs.get .rbx = s.regs.get .rdx
  table : out.regs.get .rcx = s.regs.get .rcx
  output : out.regs.get .rdi = s.regs.get .rdi
  stack : out.regs.get .rsp = s.regs.get .rsp
  zero : pack (limbWords out) = 0

set_option maxRecDepth 12000 in
theorem setup_effect (s : Cpu) (live : s.ms = none) : SetupResult s (execute setup s) := by
  constructor <;>
    simp (config := {decide := true}) [setup, execute, move_effect, clear_effect, live,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, limbWords, pack]

structure EntryResult (s out : Cpu) : Prop where
  memory : out.mem = pushedMemory s 6
  live : out.ms = none
  pc : out.rip = s.rip + 28#64
  input : out.regs.get .rsi = s.regs.get .rsi
  pair : out.regs.get .rbx = s.regs.get .rdx
  table : out.regs.get .rcx = s.regs.get .rcx
  output : out.regs.get .rdi = s.regs.get .rdi
  stack : out.regs.get .rsp = s.regs.get .rsp - 48#64
  zero : pack (limbWords out) = 0

theorem entry_effect (s : Cpu) (live : s.ms = none) : EntryResult s (execute entry s) := by
  obtain ⟨stack, rip, liveSaved, kept⟩ := saved_state s
  have ready := setup_effect (pushed s) (liveSaved.trans live)
  have split : execute entry s = execute setup (execute pushCode s) := by
    simp only [entry_shape, execute, List.foldl_append]
  have stacked : execute pushCode s = pushed s := run_save_registers saveSlots s live
  rw [split, stacked]
  refine ⟨ready.memory.trans (pushed_memory s), ready.live, ?_, ready.input.trans (kept .rsi (by simp)),
    ready.pair.trans (kept .rdx (by simp)), ready.table.trans (kept .rcx (by simp)),
    ready.output.trans (kept .rdi (by simp)), ready.stack.trans stack, ready.zero⟩
  rw [ready.pc, rip, BitVec.add_assoc]
  rfl

def writeLimbs (m : Mem) (p : Word) (w : Crypto.P256.ModAdd.Words) : Mem :=
  m.writeSize .q p w.low |>.writeSize .q (p + 8#64) w.midLow
    |>.writeSize .q (p + 16#64) w.midHigh |>.writeSize .q (p + 24#64) w.high

theorem write_effect (s : Cpu) (live : s.ms = none) :
    let out := execute stores s
    out.mem = writeLimbs s.mem (s.regs.get .rdi) (accumLimbs s) ∧
      out.regs = s.regs ∧ out.rip = s.rip + 15#64 ∧ out.ms = none := by
  simp (config := {decide := true}) [stores, execute, save_word_effect, live, writeLimbs, accumLimbs, BitVec.add_assoc]

def restore : List Instr := returnSlots.map popInstruction ++ [⟨.ret, 1⟩]

private theorem run_restores (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    execute (slots.map popInstruction) s = slots.foldl restoreSlot s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons, List.foldl_cons, execute, pop_step _ _ live]
    exact ih (restoreSlot s slot) live

def poppedCPU (s : Cpu) : Cpu := returnSlots.foldl restoreSlot s

private theorem popped_stack (s : Cpu) : (poppedCPU s).regs.get .rsp = s.regs.get .rsp + 48#64 := by
  simp (config := {decide := true}) [poppedCPU, returnSlots, restoreSlot, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc]

private theorem popped_register (s : Cpu) (i : Fin 6) :
    (poppedCPU s).regs.get (Crypto.X86_64.savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;>
    simp (config := {decide := true}) [poppedCPU, returnSlots, restoreSlot, Crypto.X86_64.savedReg,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc] <;> rfl

private theorem pop_fields (slots : List (GPR × Nat)) (s : Cpu) :
    (slots.foldl restoreSlot s).mem = s.mem ∧ (slots.foldl restoreSlot s).ms = s.ms := by
  induction slots generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons slot rest ih => exact ih (restoreSlot s slot)

structure ReturnResult (s out : Cpu) : Prop where
  memory : out.mem = s.mem
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 56#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp + 48#64)
  registers : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) =
    s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * (5 - i.val)))

private def finishReturn (s : Cpu) : Cpu := { s with
  regs := s.regs.set .rsp (s.regs.get .rsp + 8#64)
  rip := s.mem.readSize .q (s.regs.get .rsp) }

private theorem return_step (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.step ⟨.ret, 1⟩ s = finishReturn s := by
  simp [finishReturn, X86.step, Cpu.stopped, live, Cpu.readMem, Cpu.setReg, Value.writeView, canonicalTarget]

private theorem finish_frame (s : Cpu) :
    (finishReturn s).mem = s.mem ∧ (finishReturn s).ms = s.ms ∧
      (finishReturn s).regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      (finishReturn s).rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      ∀ r : GPR, .rsp ≠ r → (finishReturn s).regs.get r = s.regs.get r :=
by
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · exact Regs.get_set_same s.regs .rsp (s.regs.get .rsp + 8#64)
  · intro r h
    exact Regs.get_set_ne s.regs .rsp r (s.regs.get .rsp + 8#64) h

private theorem popped_fields (s : Cpu) : (poppedCPU s).mem = s.mem ∧ (poppedCPU s).ms = s.ms :=
  pop_fields returnSlots s

private theorem pop_then_return (s : Cpu) (live : s.ms = none) :
    execute restore s = X86.step ⟨.ret, 1⟩ (poppedCPU s) := by
  have split : execute restore s = X86.step ⟨.ret, 1⟩ (execute (returnSlots.map popInstruction) s) := by
    simp only [restore, execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact split.trans (congrArg (X86.step ⟨.ret, 1⟩) (run_restores returnSlots s live))

private theorem saved_diff (i : Fin 6) : .rsp ≠ Crypto.X86_64.savedReg i := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> simp [Crypto.X86_64.savedReg]

attribute [local irreducible] poppedCPU execute finishReturn

theorem restore_effect (s : Cpu) (live : s.ms = none)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp + 48#64)) = true) :
    ReturnResult s (execute restore s) := by
  let popped := poppedCPU s
  obtain ⟨memory, ms⟩ := popped_fields s
  have sp : popped.regs.get .rsp = s.regs.get .rsp + 48#64 := popped_stack s
  have target : canonical (popped.mem.readSize .q (popped.regs.get .rsp)) = true := by
    change popped.mem = s.mem at memory
    rw [sp, memory]
    exact ret
  have final : execute restore s = finishReturn popped :=
    (pop_then_return s live).trans (return_step popped (ms.trans live) target)
  obtain ⟨outMemory, outStatus, outStack, outRip, outReg⟩ := finish_frame popped
  rw [final]
  refine ⟨outMemory.trans memory, outStatus.trans (ms.trans live), ?_, ?_, ?_⟩
  · rw [outStack, sp, BitVec.add_assoc]
    rfl
  · rw [outRip, sp, show popped.mem = _ from memory]
  · intro i
    exact (outReg _ (saved_diff i)).trans (popped_register s i)

theorem restore_keeps_rax (s : Cpu) (live : s.ms = none)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp + 48#64)) = true) :
    (execute restore s).regs.get .rax = s.regs.get .rax := by
  obtain ⟨memory, ms⟩ := popped_fields s
  have target : canonical ((poppedCPU s).mem.readSize .q ((poppedCPU s).regs.get .rsp)) = true := by
    rw [popped_stack, memory]
    exact ret
  rw [pop_then_return s live, return_step _ (ms.trans live) target]
  rw [(finish_frame _).2.2.2.2 .rax (by decide)]
  unfold poppedCPU
  simp [returnSlots, restoreSlot]

end Crypto.P256.ModMul.X86_64
