import Proofs.KzgRecoverCellsAndKzgProofs.X86RowControl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)


def input (s : Cpu) := s.regs.get .r12 + (s.regs.get .rax <<< 11)
def output (s : Cpu) := s.regs.get .r13 + (s.regs.get .rax <<< 11)

theorem arguments (s : Cpu) (live : s.ms = none) :
    let t := execute (code .args) s
    t.regs.get .rdi = input s ∧
    t.regs.get .rsi = s.rip + 1247#64 ∧
    t.regs.get .rdx = output s ∧
    t.rip = s.rip + 20#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.ms = none ∧
    bank t = bank s := by
  simp only [code,execute,List.foldl_cons,List.foldl_nil]
  rw [step_shift_reg_nonzero _ _ _ _ live (by decide),
    step_lea _ .rdx _ (by exact live) rfl,step_lea _ .rdi _ (by exact live) rfl,
    step_lea _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [input,output,bank,live,Value.writeView_q,Flags.shiftCount,
    Regs.get_set_ne,Cpu.getReg,Value.trunc_q,Ea.offset,Scale.toVal,BitVec.add_assoc]

#print axioms arguments
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
