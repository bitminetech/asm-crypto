import Proofs.X86_64.Memory64
import Proofs.KzgChallenge.X86Setup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Capacity
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Install

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 27000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

def firstPair (s : Cpu) :=
  let base := s.regs.get .r15
  (s.mem.writeSize .q base (s.mem.readSize .q (s.regs.get .rsp))).writeSize .q
    (base + 8#64) (base + 2288#64)

structure Raw (s : Cpu) (b : Buffers) (q : Request) : Prop where
  lists : b.Lists (byteView s.mem)
  commitments : s.regs.get .rbx = b.commitments.region.base
  commitmentIndices : s.regs.get .rbp = b.commitmentIndices.region.base
  cellIndices : s.regs.get .r12 = b.cellIndices.region.base
  cells : s.regs.get .r13 = b.cells.region.base
  proofs : s.regs.get .r14 = b.proofs.region.base
  dest : s.regs.get .r15 = b.request.base
  live : s.ms = none
  m : s.mem.readSize .q (s.regs.get .rsp) = BitVec.ofNat 64 q.m
  n : (firstPair s).readSize .q (s.regs.get .rsp + 8#64) = BitVec.ofNat 64 q.n

structure Placed (s u : Cpu) (b : Buffers) (q : Request) : Prop where
  pc : u.rip = s.rip + 88#64
  stack : u.regs.get .rsp = s.regs.get .rsp
  commitments : u.regs.get .rbx = b.commitments.data
  commitmentIndices : u.regs.get .rbp = b.commitmentIndices.data
  cellIndices : u.regs.get .r12 = b.cellIndices.data
  cells : u.regs.get .r13 = b.cells.data
  proofs : u.regs.get .r14 = b.proofs.data
  dest : u.regs.get .r15 = b.request.base
  live : u.ms = none
  memory : byteView u.mem = (b.install q (byteView s.mem)).write64 (s.regs.get .rsp + 16#64) 0

theorem request_effect (s : Cpu) (b : Buffers) (q : Request) (h : Raw s b q) :
    Placed s (execute request s) b q := by
  rw [request_bytes]
  obtain ⟨lists,commitments,commitmentIndices,cellIndices,cells,proofs,dest,live,m,n⟩ := h
  obtain ⟨off0,off1,off2,off3,off4⟩ := lists
  simp only [firstPair,dest,m,b.table_base q.m] at n
  simp only [requestOps,execute,List.foldl_cons,List.foldl_nil]
  constructor <;> simp (config := {decide := true}) [step,Cpu.stopped,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.readMem,Cpu.writeMem,fromReg,Regs.get_set_same,Regs.get_set_ne,Cpu.getReg,
    Ea.addr,Ea.offset,Value.trunc_q,Value.writeView_q,Flags.addResult,BitVec.add_assoc,live,
    commitments,commitmentIndices,cellIndices,cells,proofs,dest,m,n,byteView_read64,byteView_write64,
    off0,off1,off2,off3,off4,b.install_eq,Buffers.putRequest,b.table_base q.m]

#print axioms request_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
