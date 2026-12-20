import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerLaunch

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



structure Columns (l : Caller.Layout) (v : Input) (s : CPU) : Prop where
  zs : s.reg 27 = l.work + BitVec.ofNat 64 (8 + (532480 + 288 * v.blobs.size))
  ys : s.reg 8 = l.work + BitVec.ofNat 64 (8 + (532480 + 320 * v.blobs.size))
  powers : s.mem.read64 (s.reg 2 + 0#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 352 * v.blobs.size))
  products : s.mem.read64 (s.reg 2 + 8#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 384 * v.blobs.size))
  differences : s.mem.read64 (s.reg 2 + 16#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 416 * v.blobs.size))
  message : s.mem.read64 (s.reg 2 + 24#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 560 * v.blobs.size))
  msm : s.mem.read64 (s.reg 2 + 32#64) = l.work + BitVec.ofNat 64 (8 + (532568 + 720 * v.blobs.size))

variable {l : Caller.Layout} {v : Input} {e : Events}

theorem Start.columns (h : Start ctx s) (args : Parameters l v s) :
    Columns l v (cpu s) := by
  constructor
  · rw [h.finish.2.2.2.2.1,h.slots.2.2.2.2.2.2.1]
    simp only [h.strides.2.2.2.2.2.1,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2.2.2.1,h.slots.2.2.2.2.2.2.2]
    simp only [h.strides.2.2.2.2.2.2.1,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2.2.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.2.2.2.1,h.strides.2.2.2.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2.2.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.2.2.2.1,h.strides.2.2.2.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2.2.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.2.2.2.1,h.strides.2.2.2.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2.2.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.2.2.2.1,h.strides.2.2.2.2.2.2.2.1,h.strides.2.2.2.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2.2.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same]
    simp only [h.slots.2.2.2.1,h.slots.1.2.2.2.2.2.2.2,h.strides.1.2.2.2.2.2.2.2,h.strides.2.2.2.2.2.2.1,h.strides.2.2.2.2.2.2.2.1,h.strides.2.2.2.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
