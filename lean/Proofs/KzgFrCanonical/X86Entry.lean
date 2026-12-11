import Proofs.KzgFrCanonical.X86Code
import Proofs.KzgFrMul.X86Call
import Proofs.Poly1305.X86MacFragments
import Proofs.BlsFpNeg.X86Forms
import Proofs.Poly1305.X86AeadMacArgs

namespace Crypto.Kzg.FrCanonical.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (lea_stack saveSlots saveRegister run_save_registers)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect)

private def clear : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def increment : Instr := ⟨.bin .add .d (.reg .rax) (.imm 1), 3⟩

private theorem clear_effect (s : Cpu) (live : s.ms = none) :
    X86.step clear s = {
      s with
      regs := s.regs.set .rax 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
      rip := s.rip + 2#64 } := by
  rw [clear, step_xor_reg_reg _ _ _ (show Live s from live)]
  simp [Value.writeView, Value.trunc]

private theorem increment_effect (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64) :
    X86.step increment s = {
      s with
      regs := s.regs.set .rax 1
      flags := Flags.add .d 0 1 s.flags
      rip := s.rip + 3#64 } := by
  simp (config := {decide := true}) [increment, X86.step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Value.trunc, Size.mask, Flags.addResult, zero]

def literalMemory (m : Mem) (address : Val) : Mem :=
  let b := ((m.writeSize .q (address + 8#64) 0).writeSize .q (address + 16#64) 0).writeSize .q (address + 24#64) 0
  b.writeSize .q address 1

structure LiteralReady (s t : Cpu) : Prop where
  mem : t.mem = literalMemory s.mem (s.regs.get .rsp)
  ptr : t.regs.get .rsi = s.regs.get .rsp
  stack : t.regs.get .rsp = s.regs.get .rsp
  dst : t.regs.get .rdx = s.regs.get .rsi
  src : t.regs.get .rdi = s.regs.get .rdi
  pc : t.rip = s.rip + 31#64
  live : t.ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
theorem literal_effect (s : Cpu) (live : s.ms = none) : LiteralReady s (execute placeOne s) := by
  have program :
      placeOne = [clear, saveWord .rsp 8 .rax 5, saveWord .rsp 16 .rax 5, saveWord .rsp 24 .rax 5,
        increment, saveWord .rsp 0 .rax 4, ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩,
        ⟨.lea .q .rsi { base := some .rsp, disp := 0#64 }, 4⟩] := by rfl
  rw [program]
  constructor <;>
    simp (config := {decide := true}) [execute, clear_effect, increment_effect, save_word_effect, lea_stack, step_mov_reg_reg, Live, live,
      Cpu.getReg, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, literalMemory]

open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

def observations : List Instr → Cpu → List Event
  | [], _ => []
  | i :: tail, s => (s.rip, i, (localAccesses s i).getD []) :: observations tail (step i s)

theorem observations_append (a b : List Instr) (s : Cpu) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, List.cons_append, ih, execute, List.foldl_cons]

def literalEvents (pc sp : Val) : List Event :=
  [(pc, clear, []),
   (pc + 2#64, saveWord .rsp 8 .rax 5, [⟨true, sp + 8#64, 8⟩]),
   (pc + 7#64, saveWord .rsp 16 .rax 5, [⟨true, sp + 16#64, 8⟩]),
   (pc + 12#64, saveWord .rsp 24 .rax 5, [⟨true, sp + 24#64, 8⟩]),
   (pc + 17#64, increment, []),
   (pc + 20#64, saveWord .rsp 0 .rax 4, [⟨true, sp, 8⟩]),
   (pc + 24#64, ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩, []),
   (pc + 27#64, ⟨.lea .q .rsi { base := some .rsp, disp := 0#64 }, 4⟩, [])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem literal_events (s : Cpu) (live : s.ms = none) :
    observations placeOne s = literalEvents s.rip (s.regs.get .rsp) := by
  have program :
      placeOne = [clear, saveWord .rsp 8 .rax 5, saveWord .rsp 16 .rax 5, saveWord .rsp 24 .rax 5,
        increment, saveWord .rsp 0 .rax 4, ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩,
        ⟨.lea .q .rsi { base := some .rsp, disp := 0#64 }, 4⟩] := rfl
  have clear_access (u : Cpu) : localAccesses u clear = some [] := rfl
  have add_access (u : Cpu) : localAccesses u increment = some [] := rfl
  have lea_access (u : Cpu) :
      localAccesses u ⟨.lea .q .rsi { base := some .rsp, disp := 0#64 }, 4⟩ = some [] := rfl
  have mov_access (u : Cpu) :
      localAccesses u ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩ = some [] := rfl
  have save_access (u : Cpu) (off : Val) (len : Nat) :
      localAccesses u (saveWord .rsp off .rax len) = some [⟨true, u.regs.get .rsp + off, 8⟩] := by
    change Crypto.Poly1305.X86_64.localAccesses u (saveWord .rsp off .rax len) = _
    exact Crypto.Poly1305.X86_64.save_word_accesses _ _ _ _ _
  have add_zero (x : Val) : x + (0 : Val) = x := BitVec.add_zero x
  rw [program]
  simp (config := {decide := true}) only [observations, literalEvents, clear_access, add_access, lea_access, mov_access, save_access,
    clear_effect, increment_effect, save_word_effect, step_mov_reg_reg, Live, live, Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc, BitVec.add_zero, add_zero, Option.getD_some]
  rfl

end Crypto.Kzg.FrCanonical.X86_64
