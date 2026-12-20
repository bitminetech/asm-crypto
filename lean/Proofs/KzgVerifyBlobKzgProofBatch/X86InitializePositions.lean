import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeLocations

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Records (Context Events)


attribute [local irreducible] loadedArgs scaled stored cpu

variable {ctx : Context} {s t : Cpu}
open Crypto.X86_64 (byteView byteView_read64)

structure Parameters (l : Caller.Layout) (v : Input) (s : Cpu) : Prop where
  cfg : s.regs.get .rbx = l.settings
  blobs : s.regs.get .rsi = l.blobs.area.base
  keys : s.regs.get .rdx = l.commitments.area.base
  proofs : s.regs.get .rcx = l.proofs.area.base
  scratch : s.regs.get .r14 = l.work
  out : s.regs.get .r15 = l.valid
  count : s.regs.get .r13 = BitVec.ofNat 64 v.blobs.size

structure Positions (l : Caller.Layout) (v : Input) (s : Cpu) : Prop where
  cfg : s.regs.get .rbx = l.settings
  blobs : s.regs.get .rbp = (l.buffers v).blobs.base
  keys : s.regs.get .r12 = (l.buffers v).commitments.base
  proofs : s.mem.readSize .q (s.regs.get .rsp + 72#64) = (l.buffers v).proofs.base
  scratch : s.regs.get .r14 = l.work + 8#64
  out : s.regs.get .r15 = l.valid
  count : s.regs.get .r13 = BitVec.ofNat 64 v.blobs.size
  cg : s.mem.readSize .q (s.regs.get .rsp + 0#64) = l.work + 532488#64
  pg : s.mem.readSize .q (s.regs.get .rsp + 8#64) = l.work + 532488#64 + 144#64 * BitVec.ofNat 64 v.blobs.size

variable {l : Caller.Layout} {v : Input}

theorem Start.positions (h : Start ctx s) (args : Parameters l v s)
    (data : Caller.Contents l v (byteView s.mem)) : Positions l v (cpu s) := by
  constructor
  · rw [h.keep.2.1,h.payload.2.1,args.cfg]
  · rw [h.keep.2.2.1,h.payload.2.2.1,args.blobs,byteView_read64,BitVec.add_comm]
    exact data.blobs.address _
  · rw [h.keep.2.2.2.1,h.payload.2.2.2.1,args.keys,byteView_read64,BitVec.add_comm]
    exact data.commitments.address _
  · rw [byteView_read64,h.proofAddress,h.payload.2.2.2.2.1,args.proofs,byteView_read64,BitVec.add_comm]
    exact data.proofs.address _
  · rw [h.keep.2.2.2.2.1,h.payload.2.2.2.2.2.1,args.scratch]
  · rw [h.keep.2.2.2.2.2.1,h.payload.2.2.2.2.2.2.1,args.out]
  · exact h.count.trans args.count
  · rw [byteView_read64,h.keyColumn,h.strides.2.2.2.1,h.payload.2.2.2.2.2.1,args.scratch,BitVec.add_assoc]
    rfl
  · rw [byteView_read64,h.proofColumn,h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.payload.2.2.2.2.2.1,args.scratch,
      h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.add_assoc l.work 8#64 532480#64,BitVec.mul_comm _ 144#64]
    rfl

#print axioms Start.positions
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
