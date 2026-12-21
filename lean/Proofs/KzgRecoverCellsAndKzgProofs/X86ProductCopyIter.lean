import Proofs.KzgVerifyCellKzgProofBatch.TotalCopy
import Proofs.KzgRecoverCellsAndKzgProofs.X86ProductCopyOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.ProductCopy

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute accessed)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copiedMemory copied_words_memory)
open Crypto.Kzg.ShiftVals.X86_64
open private copyPair copy_pair_memory copy_four from Proofs.KzgShiftVals.X86Copy

def copied (s : Cpu) :=
  let lo := copyPair s (s.regs.get .r13 + 1582112#64) (s.regs.get .rdi) 13
  copyPair lo (s.regs.get .r13 + 1582128#64) (s.regs.get .rdi + 16#64) 14

theorem effect (s : Cpu) (live : s.ms = none) : execute moves s = copied s := by
  simp (config := {decide := true}) [moves,copied,copyPair,execute,X86.step,Cpu.stopped,live,
    Op.lockIllegal,VMovKind.aligned,Ea.addr,Ea.offset,Cpu.setXmm,Cpu.setRip,Cpu.getXmm,
    Cpu.writeMem128,Cpu.writeMem,Cpu.getReg,BitVec.add_assoc]

theorem memory (s : Cpu)
    (srcValid : (copyRegion (s.regs.get .r13 + 1582112#64) 4).Valid)
    (dstValid : (copyRegion (s.regs.get .rdi) 4).Valid)
    (sep : (copyRegion (s.regs.get .r13 + 1582112#64) 4).Disjoint (copyRegion (s.regs.get .rdi) 4)) :
    byteView (copied s).mem =
      Crypto.Kzg.VerifyCellKzgProofBatch.Totals.copied (byteView s.mem) (s.regs.get .r13 + 1582112#64) (s.regs.get .rdi) := by
  let src := s.regs.get .r13 + 1582112#64
  let dst := s.regs.get .rdi
  have source16 : s.regs.get .r13 + 1582128#64 = src + 16#64 := by dsimp only [src]; rw [BitVec.add_assoc]; rfl
  have source24 : src + 16#64 + 8#64 = src + 24#64 := by rw [BitVec.add_assoc]; rfl
  have dest24 : dst + 16#64 + 8#64 = dst + 24#64 := by rw [BitVec.add_assoc]; rfl
  have raw : (copied s).mem = copiedMemory 4 s.mem src dst := by
    rw [copied,copy_pair_memory,source16,source24,dest24,copy_pair_memory]
    exact copy_four s.mem src dst srcValid dstValid sep
  rw [raw]
  exact copied_words_memory 4 s.mem _ _ srcValid dstValid sep

theorem registers (s : Cpu) :
    FactorCall.Keep s (copied s) ∧ (copied s).rip = s.rip + 27#64 := by
  simp (config := {decide := true}) [FactorCall.Keep,copied,copyPair,Cpu.setXmm,Cpu.setRip,
    Cpu.writeMem128,Cpu.writeMem,BitVec.add_assoc]

theorem same_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .r13 = t.regs.get .r13)
    (dst : s.regs.get .rdi = t.regs.get .rdi) :
    trace moves s = trace moves t := by
  simp (config := {decide := true}) [trace,moves,accessed,Crypto.ChaCha20.X86_64.accessForms,
    Crypto.X86_64.AccessForm.eval,X86.step,Cpu.stopped,ls,lt,VMovKind.aligned,
    Ea.addr,Ea.offset,Cpu.setXmm,Cpu.setRip,Cpu.getXmm,Cpu.writeMem128,Cpu.writeMem,
    pc,sp,dst]

#print axioms effect
#print axioms memory
#print axioms registers
#print axioms same_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.ProductCopy
