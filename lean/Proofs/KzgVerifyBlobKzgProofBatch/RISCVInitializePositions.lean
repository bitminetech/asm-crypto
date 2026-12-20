import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeLocations

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Records (Context Events)


attribute [local irreducible] loadedArgs scaled stored cpu

variable {ctx : Context} {s t : CPU}


structure Parameters (l : Caller.Layout) (v : Input) (s : CPU) : Prop where
  cfg : s.reg 9 = l.settings
  blobs : s.reg 11 = l.blobs.area.base
  keys : s.reg 12 = l.commitments.area.base
  proofs : s.reg 13 = l.proofs.area.base
  scratch : s.reg 21 = l.work
  out : s.reg 22 = l.valid
  count : s.reg 23 = BitVec.ofNat 64 v.blobs.size

structure Positions (l : Caller.Layout) (v : Input) (s : CPU) : Prop where
  cfg : s.reg 9 = l.settings
  blobs : s.reg 18 = (l.buffers v).blobs.base
  keys : s.reg 19 = (l.buffers v).commitments.base
  proofs : s.reg 20 = (l.buffers v).proofs.base
  scratch : s.reg 21 = l.work + 8#64
  out : s.reg 22 = l.valid
  count : s.reg 23 = BitVec.ofNat 64 v.blobs.size
  cg : s.reg 25 = l.work + 532488#64
  pg : s.reg 26 = l.work + 532488#64 + 144#64 * BitVec.ofNat 64 v.blobs.size

variable {l : Caller.Layout} {v : Input}

theorem Start.positions (h : Start ctx s) (args : Parameters l v s)
    (data : Caller.Contents l v s.mem) : Positions l v (cpu s) := by
  constructor
  · rw [h.keep.2.1,h.payload.2.1,args.cfg]
  · rw [h.keep.2.2.1,h.payload.2.2.1,args.blobs]
    exact data.blobs.address _
  · rw [h.keep.2.2.2.1,h.payload.2.2.2.1,args.keys]
    exact data.commitments.address _
  · rw [h.keep.2.2.2.2.1,h.payload.2.2.2.2.1,args.proofs]
    exact data.proofs.address _
  · rw [h.keep.2.2.2.2.2.1,h.payload.2.2.2.2.2.1,args.scratch]
  · rw [h.keep.2.2.2.2.2.2.1,h.payload.2.2.2.2.2.2.1,args.out]
  · exact h.count.trans args.count
  · rw [h.keyColumn,h.strides.2.2.2.1,h.payload.2.2.2.2.2.1,args.scratch,BitVec.add_assoc]
    rfl
  · rw [h.proofColumn,h.strides.2.2.2.2.1,h.payload.2.2.2.2.2.1,args.scratch,
      h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.add_assoc l.work 8#64 532480#64,BitVec.mul_comm _ 144#64]
    rfl

#print axioms Start.positions
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
