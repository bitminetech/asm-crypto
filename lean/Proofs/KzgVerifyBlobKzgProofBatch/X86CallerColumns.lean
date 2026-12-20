import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerLaunch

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
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)


structure Columns (l : Caller.Layout) (v : Input) (s : Cpu) : Prop where
  zs : s.mem.readSize .q (s.regs.get .rsp + 16#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 288 * v.blobs.size))
  ys : s.mem.readSize .q (s.regs.get .rsp + 24#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 320 * v.blobs.size))
  powers : s.mem.readSize .q (s.regs.get .rsp + 32#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 352 * v.blobs.size))
  products : s.mem.readSize .q (s.regs.get .rsp + 40#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 384 * v.blobs.size))
  differences : s.mem.readSize .q (s.regs.get .rsp + 48#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 416 * v.blobs.size))
  message : s.mem.readSize .q (s.regs.get .rsp + 56#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 560 * v.blobs.size))
  msm : s.mem.readSize .q (s.regs.get .rsp + 64#64) = l.work + BitVec.ofNat 64 (8 + (532568 + 720 * v.blobs.size))

variable {l : Caller.Layout} {v : Input} {e : Events}

theorem Start.columns (h : Start ctx s) (args : Parameters l v s) :
    Columns l v (cpu s) := by
  constructor
  · rw [byteView_read64,h.finish.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,byteView_write64,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [byteView_read64,h.finish.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,byteView_write64,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [byteView_read64,h.finish.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,byteView_write64,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [byteView_read64,h.finish.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,byteView_write64,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [byteView_read64,h.finish.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,byteView_write64,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [byteView_read64,h.finish.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,byteView_write64,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [byteView_read64,h.finish.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,byteView_write64,StackSlots.same,StackSlots.other]
    simp only [h.slots.2.2.2,h.slots.1.2.2.2.2.2.2.1,h.strides.1.2.2.2.2.2.2.1,h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega

theorem Setup.columns (h : Setup ctx l v s) (r : Entrance.Run ctx v s e t true) :
    Columns l v (first s) := by
  have enter := h.front.entry
  obtain ⟨_,access,eq⟩ := h.front.next r
  have step := fromEntry enter r access
  have args := Entrance.parameters_of_capture h.args enter eq
  cases r.result with
  | accepted _ actual _ _ =>
    rw [first,← actual]
    exact step.columns args

#print axioms Start.columns
#print axioms Setup.columns
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
