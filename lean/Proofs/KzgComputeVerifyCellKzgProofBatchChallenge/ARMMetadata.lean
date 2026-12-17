import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCapacity
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Install

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 27000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported

structure Raw (s : State) (b : Buffers) (q : Request) : Prop where
  lists : b.Lists s.mem
  commitments : s.readReg64 .x19 = b.commitments.region.base
  commitmentIndices : s.readReg64 .x20 = b.commitmentIndices.region.base
  cellIndices : s.readReg64 .x21 = b.cellIndices.region.base
  cells : s.readReg64 .x22 = b.cells.region.base
  proofs : s.readReg64 .x23 = b.proofs.region.base
  dest : s.readReg64 .x24 = b.request.base
  result : s.readReg64 .x25 = b.challenge
  m : s.readReg64 .x26 = BitVec.ofNat 64 q.m
  n : s.readReg64 .x27 = BitVec.ofNat 64 q.n
  r0 : s.mem.canRead (b.commitments.region.base + 8#64) 8 = true
  r1 : s.mem.canRead (b.commitmentIndices.region.base + 8#64) 8 = true
  r2 : s.mem.canRead (b.cellIndices.region.base + 8#64) 8 = true
  r3 : s.mem.canRead (b.cells.region.base + 8#64) 8 = true
  r4 : s.mem.canRead (b.proofs.region.base + 8#64) 8 = true
  w0 : s.mem.canWrite (b.request.base) 8 = true
  w1 : s.mem.canWrite (b.request.base + 8#64) 8 = true
  w2 : s.mem.canWrite (b.request.base + 16#64) 8 = true
  w3 : s.mem.canWrite (b.request.base + 24#64) 8 = true
  w4 : s.mem.canWrite (b.request.base + 32#64) 8 = true
  w5 : s.mem.canWrite (b.request.base + 40#64) 8 = true
  w6 : s.mem.canWrite (b.request.base + 48#64) 8 = true

structure Placed (s u : State) (b : Buffers) (q : Request) : Prop where
  pc : u.pc = s.pc + 64#64
  stack : u.sp = s.sp
  commitments : u.readReg64 .x19 = b.commitments.data
  commitmentIndices : u.readReg64 .x20 = b.commitmentIndices.data
  cellIndices : u.readReg64 .x21 = b.cellIndices.data
  cells : u.readReg64 .x22 = b.cells.data
  proofs : u.readReg64 .x23 = b.proofs.data
  dest : u.readReg64 .x24 = b.request.base
  result : u.readReg64 .x25 = b.challenge
  m : u.readReg64 .x26 = BitVec.ofNat 64 q.m
  n : u.readReg64 .x27 = BitVec.ofNat 64 q.n
  cursor : u.readReg64 .x28 = 0
  memory : u.mem = b.install q s.mem
  status : u.status = s.status

theorem request_effect (s : State) (b : Buffers) (q : Request) (h : Raw s b q) :
    Placed s (runDecoded request s) b q := by
  rw [request_bytes]
  obtain ⟨lists,commitments,commitmentIndices,cellIndices,cells,proofs,dest,result,m,n,r0,r1,r2,r3,r4,w0,w1,w2,w3,w4,w5,w6⟩ := h
  obtain ⟨off0,off1,off2,off3,off4⟩ := lists
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at commitments commitmentIndices cellIndices cells proofs dest result m n
  constructor <;> simp (config := {decide := true}) [requestOps,runDecoded,execInstWithSvc,execLdr,execStr,
    execStp,execAddSubImm,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,execMoveWide,
    checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.readSized,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,commitments,commitmentIndices,cellIndices,
    cells,proofs,dest,result,m,n,off0,off1,off2,off3,off4,r0,r1,r2,r3,r4,w0,w1,w2,w3,w4,w5,w6,
    b.install_eq,Buffers.putRequest,b.table_base q.m]

#print axioms request_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
