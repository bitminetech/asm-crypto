import Proofs.BlsG1Neg.X86Staged

namespace Crypto.BlsG1Neg.X86Profiles
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers q_trunc)
open Crypto.Poly1305.X86_64 (execute_append)

def pushed (s : Cpu) : Cpu := s

def entered (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 56#64)
    flags := Flags.sub .q (s.regs.get .rsp) 56#64 s.flags
    rip := s.rip + 4#64}

theorem entry_effect (s : Cpu) (live : s.ms = none) : execute entry s = entered s := by
  simp only [entry, execute, List.foldl_cons, List.foldl_nil]
  rw [step_sub_reg_imm _ _ _ live, Value.writeView_q, q_trunc]
  simp [entered, Cpu.getReg, Flags.subResult, q_trunc]

theorem entry_public (s : Cpu) :
    (entered s).regs.get .rdi = s.regs.get .rdi ∧
    (entered s).regs.get .rsi = s.regs.get .rsi ∧
    (entered s).regs.get .rsp = s.regs.get .rsp - 56#64 ∧
    (entered s).rip = s.rip + 4#64 ∧ (entered s).ms = s.ms := by
  simp (config := {decide := true}) [entered, Regs.get_set_same, Regs.get_set_ne]

#print axioms entry_public
#print axioms entry_effect
end Crypto.BlsG1Neg.X86Profiles
