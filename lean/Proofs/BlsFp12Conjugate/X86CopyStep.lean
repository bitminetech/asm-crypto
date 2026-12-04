import Proofs.BlsFp12Conjugate.X86Code
import Proofs.BlsFp2Neg.X86Entry
import X86.Theorems

namespace Crypto.BlsFp12Conjugate.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

theorem copy_word (s : Cpu) (live : s.ms = none) :
    let out := execute copyWord s
    out.mem = s.mem.writeSize .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rcx)) ∧
    out.regs.get .rcx = s.regs.get .rcx + 8#64 ∧ out.regs.get .rdx = s.regs.get .rdx + 8#64 ∧
    out.rip = s.rip + 14#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .rbp = s.regs.get .rbp := by
  simp only [copyWord, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl, step_mov_mem_reg .q _ .rax (by exact live) rfl,
    lea_reg _ .rcx .rcx 8 4 (by exact live), lea_reg _ .rdx .rdx 8 4 (by exact live)]
  simp (config := {decide := true}) [Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, fromReg,
    Value.writeView_q, Regs.get_set_ne, live, BitVec.add_assoc]

end Crypto.BlsFp12Conjugate.X86_64
