import Proofs.KzgRecoverCellsAndKzgProofs.X86GapNext
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.X86_64 (byteView byteView_write64 dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate (add_step)

def dest (s : Cpu) := s.regs.get .r13 + s.regs.get .r8 * 8#64 + 1581056#64

theorem save (s : Cpu) (live : s.ms = none) :
    let t := move .save s
    Stable s t ∧ (byteView t.mem) = (byteView s.mem).write64 (dest s) (s.regs.get .rdx) ∧
    t.regs.get .rdx = s.regs.get .rdx ∧ t.regs.get .r8 = s.regs.get .r8 + 1 ∧
    t.rip = s.rip + 12#64 := by
  simp only [move,code,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_mem_reg _ _ _ live rfl,add_step _ _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [Stable,bank,dest,byteView_write64,
    Cpu.readOperand,Cpu.getReg,Value.trunc_q,Ea.addr,Ea.offset,Regs.get_set_ne,Scale.toVal,BitVec.add_assoc]

theorem save_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (eq : dest s = dest t) :
    blockLog .save s = blockLog .save t := by
  simp [dest,BitVec.add_assoc] at eq
  simp (config := {decide := true}) [blockLog,code,rangeEvents,localAccesses,dataAccesses,
    operandAccess,Ea.addr,Ea.offset,Size.bytes,Scale.toVal,X86.step,Cpu.stopped,ls,lt,
    Cpu.setRip,Cpu.writeOperand,Cpu.writeMem,BitVec.add_assoc,pc,eq]

#print axioms save
#print axioms save_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
