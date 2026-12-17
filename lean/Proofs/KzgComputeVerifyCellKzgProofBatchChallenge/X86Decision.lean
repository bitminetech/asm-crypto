import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Counts
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86GuardKept
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

structure Arguments (s : Cpu) (b : Buffers) (q : Request) : Prop where
  headers : b.Headers q (byteView s.mem)
  payload : b.Payload q (byteView s.mem)
  live : s.ms = none
  commitments : s.regs.get .rdi = b.commitments.region.base
  commitmentIndices : s.regs.get .rsi = b.commitmentIndices.region.base
  cellIndices : s.regs.get .rdx = b.cellIndices.region.base
  cells : s.regs.get .rcx = b.cells.region.base
  proofs : s.regs.get .r8 = b.proofs.region.base
  dest : s.regs.get .r9 = b.scratch.base
  localFrame : LocalFrame s b

structure BlockInputs (s : Cpu) (b : Buffers) (q : Request) : Prop where
  headers : b.Headers q (byteView s.mem)
  payload : b.Payload q (byteView s.mem)
  live : s.ms = none
  commitments : s.regs.get .rbx = b.commitments.region.base
  commitmentIndices : s.regs.get .rbp = b.commitmentIndices.region.base
  cellIndices : s.regs.get .r12 = b.cellIndices.region.base
  cells : s.regs.get .r13 = b.cells.region.base
  proofs : s.regs.get .r14 = b.proofs.region.base
  dest : s.regs.get .r15 = b.scratch.base
  m : s.mem.readSize .q (s.regs.get .rsp) = BitVec.ofNat 64 q.m
  n : s.mem.readSize .q (s.regs.get .rsp + 8#64) = BitVec.ofNat 64 q.n

variable {s u : Cpu} {b : Buffers} {q : Request}

theorem Arguments.captured (a : Arguments s b q) (v : b.Valid q) (c : Captured s u) :
    BlockInputs u b q ∧ u.regs.get .rax = BitVec.ofNat 64 q.m + BitVec.ofNat 64 q.n := by
  obtain ⟨h,p⟩ := c.inputs v a.localFrame a.headers a.payload
  obtain ⟨m,n,sm,sn⟩ := c.read_counts v a.localFrame a.headers a.commitments a.commitmentIndices
  refine ⟨⟨h,p,c.live,
    c.commitments.trans a.commitments,
    c.commitmentIndices.trans a.commitmentIndices,
    c.cellIndices.trans a.cellIndices,
    c.cells.trans a.cells,
    c.proofs.trans a.proofs,
    c.dest.trans a.dest,
    sm,sn⟩,?_⟩
  rw [c.counts,m,n]

theorem BlockInputs.kept (a : BlockInputs s b q) (c : GuardKept s u) :
    BlockInputs u b q := by
  refine ⟨by rw [c.memory]; exact a.headers,by rw [c.memory]; exact a.payload,c.live,
    c.commitments.trans a.commitments,
    c.commitmentIndices.trans a.commitmentIndices,
    c.cellIndices.trans a.cellIndices,
    c.cells.trans a.cells,
    c.proofs.trans a.proofs,
    c.dest.trans a.dest,
    ?_,?_⟩
  · rw [c.memory,c.stack,a.m]
  · rw [c.memory,c.stack,a.n]

def tested (s : Cpu) := guardRun (execute capture s)

theorem Arguments.test (a : Arguments s b q) (v : b.Valid q)
    (target : canonical (s.rip + 491#64) = true) :
    Captured s (execute capture s) ∧ GuardKept (execute capture s) (tested s) ∧
    BlockInputs (tested s) b q ∧
    (tested s).rip = s.rip + if b.scratch.bytes < required q then 491#64 else 60#64 := by
  have c := capture_effect s a.live
  obtain ⟨pre,counts⟩ := a.captured v c
  have jump : canonical ((execute capture s).rip + 453#64) = true := by
    rw [c.pc,BitVec.add_assoc]
    exact target
  have keep := guard_kept _ c.live jump
  have pc := capacity_pc _ q.m q.n v.commitments.bound v.commitmentIndices.bound counts c.live jump
  refine ⟨c,keep,pre.kept keep,?_⟩
  rw [pre.dest,byteView_read64,pre.headers.capacity,c.pc,BitVec.add_assoc] at pc
  rw [tested,pc,required]
  split <;> rfl

#print axioms Arguments.test
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
