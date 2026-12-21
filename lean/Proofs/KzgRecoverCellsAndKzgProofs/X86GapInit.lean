import Proofs.KzgRecoverCellsAndKzgProofs.X86GapSearch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)
theorem init (s : Cpu) (live : s.ms = none) :
    let t := move .init s
    bank t = bank s ∧ t.mem = s.mem ∧ t.ms = s.ms ∧
    t.regs.get .rdx = 0 ∧ t.regs.get .r8 = 0 ∧ t.rip = s.rip + 5#64 := by
  simp only [move,code,execute,List.foldl_cons,List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ live,step_xor_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [bank,Regs.get_set_ne,Flags.logic,Flags.fromResult,Value.trunc,Value.writeView,Size.mask,BitVec.add_assoc]

theorem reset (s : Cpu) (live : s.ms = none) :
    let t := move .reset s
    Keep s t ∧ t.regs.get .rcx = 0 ∧ t.rip = s.rip + 2#64 := by
  simp only [move,code,execute,List.foldl_cons,List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ live]
  simp (config := {decide := true}) [Keep,Stable,bank,Regs.get_set_ne,Value.trunc,Value.writeView,Size.mask]

theorem start_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    blockLog .init s = blockLog .init t ∧ blockLog .reset s = blockLog .reset t := by
  simp (config := {decide := true}) [blockLog,code,pc,rangeEvents,localAccesses,dataAccesses,operandAccess,X86.step,
    Cpu.stopped,ls,lt,Cpu.setRip,Cpu.setFlags,Cpu.writeOperand,Cpu.setReg]

#print axioms init
#print axioms reset
#print axioms start_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
