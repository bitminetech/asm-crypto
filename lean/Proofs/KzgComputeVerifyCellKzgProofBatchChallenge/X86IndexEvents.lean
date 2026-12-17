import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexScan
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Validator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

namespace IndexMark
open Crypto.Baseline (Address Region)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.Poly1305.X86_64 (localAccesses)

variable {s u : Cpu} {b : Buffers} {q : Request} {base : Address}

def events (b : Buffers) (pc sp : Address) : IndexMark q → Trace
  | .test _ => [(pc,indexTestOps[0], [⟨false,sp+8#64,8⟩]),(pc+5#64,indexExitOps[0],[])]
  | .check i => [(pc,readIndexOps[0],[⟨false,(b.commitmentIndices.item 8 i.val).base,8⟩]),
      (pc+5#64,readIndexOps[1],[⟨false,sp,8⟩]),(pc+9#64,indexBadOps[0],[])]
  | .back _ => [(pc,indexNextOps[0],[]),(pc+4#64,indexBackOps[0],[])]

theorem observes (j : IndexMark q) (a : j.enabled b s) :
    j.block.trace s = events b s.rip (s.regs.get .rsp) j := by
  cases j with
  | test k =>
    change AtHead s b q .index k at a
    have live := a.data.live
    rw [block,Block.trace,Block.code,indexTest_bytes,indexExit_bytes]
    simp only [events,indexTestOps,indexExitOps,List.cons_append,List.nil_append,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,
      Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem,Size.bytes]
  | check i =>
    change AtHead s b q .index i.val at a
    have ptr := a.data.commitmentIndices
    have cur : s.regs.get .rax = BitVec.ofNat 64 i.val := a.position
    have address : b.commitmentIndices.data + BitVec.ofNat 64 i.val * 8#64 =
        (b.commitmentIndices.item 8 i.val).base :=
      (BitVec.add_comm _ _).trans (b.commitmentIndices.scaled _ _)
    have live := a.data.live
    rw [block,Block.trace,Block.code,readIndex_bytes,indexBad_bytes]
    simp only [events,readIndexOps,indexBadOps,List.cons_append,List.nil_append,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,
      Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem,Size.bytes,Scale.toVal,BitVec.add_assoc,
      Cpu.setReg,Cpu.writeOperand,Value.writeView_q,Regs.get_set_ne,ptr,cur,address]
  | back i =>
    change Working s b q q.m ∧ _ at a
    have live := a.1.live
    rw [block,Block.trace,Block.code,indexNext_bytes,indexBack_bytes]
    simp only [events,indexNextOps,indexBackOps,List.cons_append,List.nil_append,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.getReg,
      Value.trunc_q,Cpu.setFlags,Cpu.setRip,
      Cpu.setReg,Cpu.writeOperand,Value.writeView_q]

#print axioms observes
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
