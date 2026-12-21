import Proofs.KzgRecoverCellsAndKzgProofs.X86GapInit

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem advance_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-33#64)) = true) :
    let t := move .next s
    Stable s t ∧ t.mem = s.mem ∧ t.regs.get .r8 = s.regs.get .r8 ∧
    t.regs.get .rdx = s.regs.get .rdx + 1 ∧
    t.rip = s.rip + (if (s.regs.get .rdx + 1).toNat < 128 then (-33#64) else 13#64) := by
  have ops : code .next = [Scatter.Control.inc,⟨.bin .cmp .q (.reg .rdx) (.imm 128),7⟩,
    ⟨.jcc .b (-46#64),2⟩] := rfl
  simp only [move,ops,execute,List.foldl_cons,List.foldl_nil]
  rw [Scatter.Control.increased _ live,step_cmp_reg_imm _ _ _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp (config := {decide := true}) [Stable,bank,Regs.get_set_ne,Cpu.getReg,Value.trunc_q,Value.uval,
    BitVec.add_assoc]
  split <;> simp_all

theorem advance_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    rangeEvents (code .next) s = rangeEvents (code .next) t := by
  simp (config := {decide := true}) [code,rangeEvents,localAccesses,dataAccesses,
    operandAccess,X86.step,Cpu.stopped,ls,lt,
    Cpu.setRip,Cpu.setFlags,Cpu.writeOperand,Cpu.setReg,pc]

#print axioms advance_effect
#print axioms advance_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
