import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Decision
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Lengths
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

structure LengthInputs (s : Cpu) (b : Buffers) (q : Request) : Prop where
  headers : b.Headers q (byteView s.mem)
  payload : b.Payload q (byteView s.mem)
  live : s.ms = none
  commitments : s.regs.get .rbx = b.commitments.region.base
  commitmentIndices : s.regs.get .rbp = b.commitmentIndices.region.base
  cellIndices : s.regs.get .r12 = b.cellIndices.region.base
  cells : s.regs.get .r13 = b.cells.region.base
  proofs : s.regs.get .r14 = b.proofs.region.base
  dest : s.regs.get .r15 = b.request.base
  m : s.mem.readSize .q (s.regs.get .rsp) = BitVec.ofNat 64 q.m
  n : s.mem.readSize .q (s.regs.get .rsp + 8#64) = BitVec.ofNat 64 q.n
  count : s.regs.get .rax = BitVec.ofNat 64 q.n

structure Unchanged (s u : Cpu) : Prop where
  memory : u.mem = s.mem
  stack : u.regs.get .rsp = s.regs.get .rsp
  live : u.ms = none

variable {s u w : Cpu} {b : Buffers} {q : Request}

theorem Unchanged.trans (a : Unchanged s u) (c : Unchanged u w) : Unchanged s w :=
  ⟨c.memory.trans a.memory,c.stack.trans a.stack,c.live⟩

def beginLengths (s : Cpu) := execute (sizeA.take 2) s

theorem BlockInputs.begin_lengths (a : BlockInputs s b q) :
    LengthInputs (beginLengths s) b q ∧ Unchanged s (beginLengths s) ∧
    (beginLengths s).rip = s.rip + 9#64 := by
  have dest : s.regs.get .r15 + 8#64 = b.request.base := by rw [a.dest];rfl
  have live := a.live
  simp only [beginLengths,sizeA_bytes,sizeAOps,List.take_succ_cons,List.take_zero,
    execute,List.foldl_cons,List.foldl_nil]
  refine ⟨?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.readMem,
      fromReg,Regs.get_set_ne,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,
      Value.writeView_q,Flags.addResult,dest]
    · exact a.headers
    · exact a.payload
    · exact a.commitments
    · exact a.commitmentIndices
    · exact a.cellIndices
    · exact a.cells
    · exact a.proofs
    · exact a.m
    · exact a.n
    · exact a.n
  · constructor <;> simp (config := {decide := true}) [step,Cpu.stopped,live,Cpu.writeOperand,
      Cpu.setReg,Cpu.setRip,Cpu.setFlags,Regs.get_set_ne]
  · simp (config := {decide := true}) [step,Cpu.stopped,live,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,BitVec.add_assoc]

theorem LengthInputs.next (a : LengthInputs s b q) (value : BitVec 64) (same bad : Val) :
    let u := lengthState s value same bad
    LengthInputs u b q ∧ Unchanged s u := by
  exact ⟨⟨a.headers,a.payload,a.live,a.commitments,a.commitmentIndices,a.cellIndices,
    a.cells,a.proofs,a.dest,a.m,a.n,a.count⟩,⟨rfl,rfl,a.live⟩⟩

#print axioms BlockInputs.begin_lengths
#print axioms LengthInputs.next
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
