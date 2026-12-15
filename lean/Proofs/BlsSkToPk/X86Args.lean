import Proofs.BlsSkToPk.X86Gate

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

theorem mulArgs_bytes : mulArgs =
    [leaWord .rdi .rsp 32 5, leaWord .rsi .rsp 0 4, leaWord .rdx .rsp 176 8] := by decide +kernel

theorem mulArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute mulArgs s
    t.regs.get .rdi = s.regs.get .rsp + 32#64 ∧ t.regs.get .rsi = s.regs.get .rsp ∧
    t.regs.get .rdx = s.regs.get .rsp + 176#64 ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 17#64 ∧ t.ms = none := by
  simp (config := {decide := true}) [mulArgs_bytes, execute, lea_word_effect, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem compressArgs_bytes : compressArgs =
    [leaWord .rdi .rsp 176 8, leaWord .rsi .rbp 0 4] := by decide +kernel

theorem compressArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := execute compressArgs s
    t.regs.get .rdi = s.regs.get .rsp + 176#64 ∧ t.regs.get .rsi = s.regs.get .rbp ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 12#64 ∧ t.ms = none := by
  simp (config := {decide := true}) [compressArgs_bytes, execute, lea_word_effect, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem success_bytes : success =
    [⟨.mov .d (.reg .rax) (.imm 0),5⟩] := by decide +kernel

theorem success_effect (s : Cpu) (live : s.ms = none) :
    let t := execute success s
    t.regs.get .rax = 0#64 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 5#64 ∧ t.ms = none := by
  simp only [success_bytes,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rax _ live]
  simp (config := {decide := true}) [Value.writeView,Value.trunc,Regs.get_set_same,
    Regs.get_set_ne,live,Cpu.setReg,Cpu.setRip]

end Crypto.BlsSkToPk.X86_64
