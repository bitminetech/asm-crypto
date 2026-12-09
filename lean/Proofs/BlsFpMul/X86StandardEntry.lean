import Proofs.BlsFpMul.X86StandardExit
import Proofs.BlsFpMul.X86ABI

namespace Crypto.BlsFpMul.X86_64.StandardCall

open X86
open Crypto.BlsFpMul.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveRegister run_save_registers)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect move move_effect)
open Crypto.Kzg.FrMul (pack)
open Crypto.Kzg.FrMul.X86_64 (clear clear_effect)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand)

def savedSix (s : Cpu) : Cpu := (stackSlots.take 6).foldl saveRegister s

def entryMemory (s : Cpu) : Mem :=
  (savedSix s).mem.writeSize .q (s.regs.get .rsp - 56#64) (s.regs.get .rdx)

structure EntryFrame (s out : Cpu) : Prop where
  memory : out.mem = entryMemory s
  live : out.ms = none
  pc : out.rip = s.rip + 48#64
  input : out.regs.get .rsi = s.regs.get .rdi
  pair : out.regs.get .rbx = s.regs.get .rsi
  output : out.regs.get .rdi = s.regs.get .rdi
  stack : out.regs.get .rsp = s.regs.get .rsp - 56#64
  zero : pack (accumulatorWords out) = 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem entry_effect (s : Cpu) (live : s.ms = none) : EntryFrame s (execute entry s) := by
  have save : execute ((stackSlots.take 6).map (fun (r, bytes) => ⟨.push .q (.reg r), bytes⟩)) s = savedSix s :=
    run_save_registers _ _ live
  rw [entry, Crypto.BlsFpMul.X86_64.execute_append, save]
  have savedLive : (savedSix s).ms = none := by simpa [savedSix, stackSlots, saveRegister] using live
  have savedSP : (savedSix s).regs.get .rsp = s.regs.get .rsp - 48#64 := by
    simp [savedSix, stackSlots, saveRegister, Regs.get_set_same, BitVec.sub_sub]
  have savedPC : (savedSix s).rip = s.rip + 10#64 := by
    simp [savedSix, stackSlots, saveRegister, BitVec.add_assoc]
  have savedReg (r : GPR) (notSP : r ≠ .rsp) : (savedSix s).regs.get r = s.regs.get r := by
    simp [savedSix, stackSlots, saveRegister, Regs.get_set_ne, Ne.symm notSP]
  have adjusted (v : Word) : (Crypto.Poly1305.addWord (v - 48#64) 18446744073709551607#64 true).1 = v - 56#64 := by
    rw [Crypto.Poly1305.addWord_result]
    simp only [Bool.toNat_true, BitVec.ofNat_one]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
  constructor <;>
    simp (config := {decide := true}) [execute, step_sub_operand, save_word_effect,
      move_effect, clear_effect, savedLive, entryMemory, savedSP, savedPC, savedReg,
      Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.getReg, Cpu.readOperand, Value.trunc_q,
      Value.writeView_q, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc,
      accumulatorWords, modulusRemainder, pack, Crypto.P256.ModAdd.subWord, adjusted]

end Crypto.BlsFpMul.X86_64.StandardCall
