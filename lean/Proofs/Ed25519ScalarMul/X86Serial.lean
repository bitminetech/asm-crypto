import Models.Ed25519ScalarMulImage
import Std.Tactic.BVDecide
import Proofs.P256ModMul.X86Serial

namespace Crypto.Ed25519.ScalarMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers)
open Crypto.Kzg.FrMul.X86_64 (decodeChunk)
open Crypto.P256.ModMul.X86_64 (pushCode restore writtenState)
open Crypto.Poly1305.X86_64 (move move_effect)

def reorder : List Instr := [move .rax .rdi, move .rdi .rcx, move .rcx .rdx, move .rdx .rsi, move .rsi .rax]

def reordered (s : Cpu) : Cpu := { s with
  regs := { s.regs with
    rax := s.regs.rdi
    rdi := s.regs.rcx
    rcx := s.regs.rdx
    rdx := s.regs.rsi
    rsi := s.regs.rdi }
  rip := s.rip + 15#64 }

def returnCode : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

theorem executeReturnCode (s : Cpu) : execute [returnCode] s = X86.step returnCode s := rfl

private def old := Crypto.P256.ModMul.X86_64.code

def core := (old.take (old.length - restore.length)).drop pushCode.length

def writeResult := pushCode ++ reorder ++ core

def code := writeResult ++ [returnCode] ++ restore

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem checkedDecode : Crypto.Ed25519.ScalarMulImage.X86_64.instructions.mapM decodeChunk = some code ∧
    code.length = 294 := by decide +kernel

theorem run_append (a b : List Instr) (s : Cpu) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

theorem reorder_effect (s : Cpu) (live : s.ms = none) : execute reorder s = reordered s := by
  simp [reorder, execute, move_effect, live, reordered, Regs.get_set_same, Regs.get_set_ne,
    Regs.get, Regs.set, BitVec.add_assoc]

theorem reorder_push (s : Cpu) (live : s.ms = none) :
    reordered (execute pushCode s) = execute pushCode (reordered s) := by
  rw [show execute pushCode s = saveSlots.foldl saveRegister s from run_save_registers saveSlots s live,
    show execute pushCode (reordered s) = saveSlots.foldl saveRegister (reordered s) from
      run_save_registers saveSlots (reordered s) live]
  simp [saveSlots, saveRegister, reordered, Regs.get, Regs.set]
  bv_decide

set_option maxRecDepth 32768 in
private theorem core_shape : pushCode ++ core = Crypto.P256.ModMul.X86_64.entry ++
    Crypto.P256.ModMul.X86_64.roundSequence Crypto.P256.ModMul.X86_64.slots ++
    (Crypto.P256.ModMul.X86_64.subtract ++ Crypto.P256.ModMul.X86_64.select) ++
    Crypto.P256.ModMul.X86_64.stores := by decide +kernel

private theorem stack_live (s : Cpu) (live : s.ms = none) : (execute pushCode s).ms = none := by
  rw [show execute pushCode s = saveSlots.foldl saveRegister s from run_save_registers saveSlots s live]
  exact live

set_option maxRecDepth 8192 in
theorem write_eq (s : Cpu) (live : s.ms = none) :
    execute writeResult s = writtenState (reordered s) := by
  unfold writeResult
  rw [run_append, run_append, reorder_effect _ (stack_live s live), reorder_push s live, ← run_append, core_shape]
  simp only [run_append, writtenState, Crypto.P256.ModMul.X86_64.reducedState]

theorem legacyWrite_eq (s : Cpu) : execute (pushCode ++ core) s = writtenState s := by
  rw [core_shape]
  simp only [run_append, writtenState, Crypto.P256.ModMul.X86_64.reducedState]

theorem success_effect (s : Cpu) (live : s.ms = none) : X86.step returnCode s =
    { s with
      regs := s.regs.set .rax 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} } := by
  rw [returnCode, X86.step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

theorem successFrame (s : Cpu) (live : s.ms = none) :
    (X86.step returnCode s).mem = s.mem ∧ (X86.step returnCode s).regs.get .rsp = s.regs.get .rsp ∧
      (X86.step returnCode s).ms = none ∧ (X86.step returnCode s).regs.get .rax = 0 := by
  rw [success_effect s live]
  exact ⟨rfl, rfl, live, rfl⟩

end Crypto.Ed25519.ScalarMul.X86_64
