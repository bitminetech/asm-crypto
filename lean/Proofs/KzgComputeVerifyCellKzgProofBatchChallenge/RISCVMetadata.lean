import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCapacity
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Install

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 27000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 hiding run
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

structure Raw (s : CPU) (b : Buffers) (q : Request) : Prop where
  lists : b.Lists s.mem
  commitments : s.reg 9#5 = b.commitments.region.base
  commitmentIndices : s.reg 18#5 = b.commitmentIndices.region.base
  cellIndices : s.reg 19#5 = b.cellIndices.region.base
  cells : s.reg 20#5 = b.cells.region.base
  proofs : s.reg 21#5 = b.proofs.region.base
  dest : s.reg 22#5 = b.request.base
  result : s.reg 23#5 = b.challenge
  m : s.reg 24#5 = BitVec.ofNat 64 q.m
  n : s.reg 25#5 = BitVec.ofNat 64 q.n

structure Placed (s u : CPU) (b : Buffers) (q : Request) : Prop where
  pc : u.pc = s.pc + 68#64
  stack : u.reg 2#5 = s.reg 2#5
  commitments : u.reg 9#5 = b.commitments.data
  commitmentIndices : u.reg 18#5 = b.commitmentIndices.data
  cellIndices : u.reg 19#5 = b.cellIndices.data
  cells : u.reg 20#5 = b.cells.data
  proofs : u.reg 21#5 = b.proofs.data
  dest : u.reg 22#5 = b.request.base
  result : u.reg 23#5 = b.challenge
  m : u.reg 24#5 = BitVec.ofNat 64 q.m
  n : u.reg 25#5 = BitVec.ofNat 64 q.n
  cursor : u.reg 26#5 = 0
  memory : u.mem = b.install q s.mem

theorem request_effect (s : CPU) (b : Buffers) (q : Request) (h : Raw s b q) :
    Placed s (run request s) b q := by
  rw [request_bytes]
  obtain ⟨lists,commitments,commitmentIndices,cellIndices,cells,proofs,dest,result,m,n⟩ := h
  obtain ⟨off0,off1,off2,off3,off4⟩ := lists
  have table : 2288#64 + b.request.base = (b.table q.m).base :=
    (BitVec.add_comm _ _).trans (b.table_base _)
  constructor <;> simp (config := {decide := true}) [requestOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,Width.store,
    reg_advance,reg_put,BitVec.add_assoc,commitments,commitmentIndices,cellIndices,cells,proofs,
    dest,result,m,n,off0,off1,off2,off3,off4,table,b.install_eq,Buffers.putRequest]

#print axioms request_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
