import Proofs.KzgFrFromU64.X86Code
import Proofs.KzgFrMul.X86Call
import Proofs.Poly1305.X86MacFragments

namespace Crypto.Kzg.FrFromU64.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (lea_stack saveSlots saveRegister run_save_registers)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect)

def clear : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
theorem clear_effect (s : Cpu) (live : s.ms = none) :
    X86.step clear s = {
      s with
      regs := s.regs.set .rax 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
      rip := s.rip + 2#64 } := by
  rw [clear, step_xor_reg_reg _ _ _ (show Live s from live)]
  simp [Value.writeView, Value.trunc]

def poolAddress : Instr :=
  ⟨.lea .q .rdx { ripRel := true, disp := BitVec.ofNat 64 (x86R2Offset - x86CallOffset) }, 7⟩

theorem locate_pool (s : Cpu) (live : s.ms = none) :
    X86.step poolAddress s = { s with
      regs := s.regs.set .rdx (s.rip + BitVec.ofNat 64 (7 + (x86R2Offset - x86CallOffset)))
      rip := s.rip + 7#64 } := by
  simp [poolAddress, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]
  rfl

def literalMemory (m : Mem) (address value : Val) : Mem :=
  let b := m.writeSize .q address value
  ((b.writeSize .q (address + 8#64) 0).writeSize .q (address + 16#64) 0).writeSize .q (address + 24#64) 0

structure LiteralReady (s t : Cpu) : Prop where
  mem : t.mem = literalMemory s.mem (s.regs.get .rsp) (s.regs.get .rsi)
  ptr : t.regs.get .rdx = s.rip + BitVec.ofNat 64 (x86R2Offset - 14)
  stack : t.regs.get .rsp = s.regs.get .rsp
  dst : t.regs.get .rdi = s.regs.get .rdi
  src : t.regs.get .rsi = s.regs.get .rsp
  pc : t.rip = s.rip + 32#64
  live : t.ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
theorem literal_effect (s : Cpu) (live : s.ms = none) : LiteralReady s (execute prepareOperands s) := by
  have program :
      prepareOperands = [saveWord .rsp 0 .rsi 4, clear, saveWord .rsp 8 .rax 5,
        saveWord .rsp 16 .rax 5, saveWord .rsp 24 .rax 5,
        ⟨.lea .q .rsi { base := some .rsp, disp := 0#64 }, 4⟩, poolAddress] := rfl
  rw [program]
  constructor <;>
    simp (config := {decide := true}) [execute, clear_effect, save_word_effect, lea_stack, locate_pool,
      live, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, literalMemory, x86R2Offset, x86CallOffset]

end Crypto.Kzg.FrFromU64.X86_64
