import Proofs.KzgFrInverse.X86One
import Proofs.KzgFrInverse.X86Invocation

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (lea_stack saveSlots saveRegister)
open Crypto.BlsG1Neg.X86_64 (CopyOutcome)

theorem power_frame_regs (s : Cpu) (r : GPR) (outside : GPR.rsp ≠ r) :
    (afterPowerFrame s).regs.get r = s.regs.get r := by
  simp only [afterPowerFrame, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister,
    Regs.get_set_ne _ _ _ _ outside]

theorem power_frame_pc (s : Cpu) : (afterPowerFrame s).rip = s.rip + 14#64 := by
  simp only [afterPowerFrame, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
  rfl

theorem power_frame_live (s : Cpu) : (afterPowerFrame s).ms = s.ms := by
  simp only [afterPowerFrame, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister]

def inputCursors (s : Cpu) : Cpu := execute copyInputCursors s

def inputCursorState (s : Cpu) : Cpu := {s with
  regs := (((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rdx)).set .rcx (s.regs.get .rsi)).set
    .rdx (s.regs.get .rsp + 32#64)
  rip := s.rip + 14#64}

theorem input_cursor_live (s : Cpu) : (inputCursorState s).ms = s.ms := rfl

theorem input_cursor_pc (s : Cpu) : (inputCursorState s).rip = s.rip + 14#64 := rfl

theorem source_lea (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rcx {base := some .rsi}, 3⟩ s =
      {s with regs := s.regs.set .rcx (s.regs.get .rsi), rip := s.rip + 3#64} := by
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

theorem input_cursors_effect (s : Cpu) (live : s.ms = none) :
    inputCursors s = inputCursorState s := by
  unfold inputCursors inputCursorState
  simp only [copyInputCursors, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ _ _ live, move_effect _ _ _ (by exact live),
    source_lea _ (by exact live), lea_stack _ _ _ _ (by exact live)]
  simp (config := {decide := true}) only [Regs.get_set_ne, BitVec.add_assoc]
  rfl

def accumulatorCursors (s : Cpu) : Cpu := execute [locateOne, setAccumulator] s

def accumulatorCursorState (s : Cpu) (table next : Val) : Cpu := {s with
  regs := (s.regs.set .rcx table).set .rdx (s.regs.get .rsp)
  rip := next}

theorem accumulator_cursor_live (s : Cpu) (table next : Val) :
    (accumulatorCursorState s table next).ms = s.ms := rfl

theorem accumulator_cursor_pc (s : Cpu) (table next : Val) :
    (accumulatorCursorState s table next).rip = next := rfl

theorem accumulator_lea (s : Cpu) (live : s.ms = none) :
    step setAccumulator s =
      {s with regs := s.regs.set .rdx (s.regs.get .rsp), rip := s.rip + 4#64} := by
  rw [setAccumulator, step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

theorem accumulator_cursors_effect {base : Val} (s : Cpu) (live : s.ms = none)
    (pc : s.rip = powerBase base + 0x54#64) :
    accumulatorCursors s = accumulatorCursorState s (linkedOne base).base (powerBase base + 0x5f#64) := by
  unfold accumulatorCursorState
  have timing : s.rip + 7#64 + 4#64 = powerBase base + 0x5f#64 := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  simp only [accumulatorCursors, execute, List.foldl_cons, List.foldl_nil]
  rw [locate_one_effect s live pc, accumulator_lea _ (by exact live)]
  simp (config := {decide := true}) only [Regs.get_set_ne, timing]
  rfl

theorem input_cursors_memory (s : Cpu) (live : s.ms = none) : (inputCursors s).mem = s.mem := by
  simp only [input_cursors_effect s live, inputCursorState]

theorem locate_one_memory (s : Cpu) (live : s.ms = none) :
    (step locateOne s).mem = s.mem := by
  rw [locateOne, step_lea _ _ _ live rfl]

theorem locate_one_live (s : Cpu) (live : s.ms = none) : (step locateOne s).ms = none := by
  rw [locateOne, step_lea _ _ _ live rfl]
  exact live

theorem accumulator_lea_memory (s : Cpu) (live : s.ms = none) :
    (step setAccumulator s).mem = s.mem := by
  rw [accumulator_lea s live]

theorem accumulator_cursors_memory (s : Cpu) (live : s.ms = none) :
    (accumulatorCursors s).mem = s.mem := by
  simp only [accumulatorCursors, execute, List.foldl_cons, List.foldl_nil]
  exact (accumulator_lea_memory _ (locate_one_live s live)).trans (locate_one_memory s live)

theorem inverse_setup_checked :
    Wrapper.inverse.checkFragment 0 (inverseFrame ++ [locateExponent, callPower]) = true := by decide +kernel

theorem power_setup_checked :
    Wrapper.power.checkFragment 0 powerSetup = true := by decide +kernel

theorem power_frame_checked : Wrapper.power.checkFragment 0 powerFrame = true := by decide +kernel

theorem base_copy_checked :
    Wrapper.power.checkFragment 14 (copyInputCursors ++ copies) = true := by decide +kernel

theorem accumulator_setup_checked :
    Wrapper.power.checkFragment 0x54 ([locateOne, setAccumulator] ++ copyOne ++ [setBitIndex]) = true := by
  decide +kernel

theorem inverse_exit_checked :
    Wrapper.inverse.checkFragment 0x1a (Crypto.HMACSHA256.X86_64.returnCode 8#64 4) = true := by decide +kernel

theorem power_exit_checked :
    Wrapper.power.checkFragment 0xe0 (resultCursors ++ copies ++ Crypto.HMACSHA256.X86_64.returnCode 72#64 4) = true := by
  decide +kernel

end Crypto.Kzg.FrInverse.X86_64
