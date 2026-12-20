import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeLocations

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)


attribute [local irreducible] loadedArgs scaled stored cpu

variable {ctx : Context} {s t : State}


structure Parameters (l : Caller.Layout) (v : Input) (s : State) : Prop where
  cfg : s.readReg64 .x19 = l.settings
  blobs : s.readReg64 .x1 = l.blobs.area.base
  keys : s.readReg64 .x2 = l.commitments.area.base
  proofs : s.readReg64 .x3 = l.proofs.area.base
  scratch : s.readReg64 .x23 = l.work
  out : s.readReg64 .x24 = l.valid
  count : s.readReg64 .x25 = BitVec.ofNat 64 v.blobs.size

structure Positions (l : Caller.Layout) (v : Input) (s : State) : Prop where
  cfg : s.readReg64 .x19 = l.settings
  blobs : s.readReg64 .x20 = (l.buffers v).blobs.base
  keys : s.readReg64 .x21 = (l.buffers v).commitments.base
  proofs : s.readReg64 .x22 = (l.buffers v).proofs.base
  scratch : s.readReg64 .x23 = l.work + 8#64
  out : s.readReg64 .x24 = l.valid
  count : s.readReg64 .x25 = BitVec.ofNat 64 v.blobs.size
  cg : s.mem.read64 (s.sp + 0#64) = l.work + 532488#64
  pg : s.mem.read64 (s.sp + 8#64) = l.work + 532488#64 + 144#64 * BitVec.ofNat 64 v.blobs.size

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
  · rw [h.proofColumn,h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.payload.2.2.2.2.2.1,args.scratch,
      h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.add_assoc l.work 8#64 532480#64]
    rfl

#print axioms Start.positions
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
