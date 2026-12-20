import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerLaunch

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



structure Columns (l : Caller.Layout) (v : Input) (s : State) : Prop where
  zs : s.mem.read64 (s.sp + 16#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 288 * v.blobs.size))
  ys : s.mem.read64 (s.sp + 24#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 320 * v.blobs.size))
  powers : s.mem.read64 (s.sp + 32#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 352 * v.blobs.size))
  products : s.mem.read64 (s.sp + 40#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 384 * v.blobs.size))
  differences : s.mem.read64 (s.sp + 48#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 416 * v.blobs.size))
  message : s.mem.read64 (s.sp + 56#64) = l.work + BitVec.ofNat 64 (8 + (532480 + 560 * v.blobs.size))
  msm : s.mem.read64 (s.sp + 64#64) = l.work + BitVec.ofNat 64 (8 + (532568 + 720 * v.blobs.size))

variable {l : Caller.Layout} {v : Input} {e : Events}

theorem Start.columns (h : Start ctx s) (args : Parameters l v s) :
    Columns l v (cpu s) := by
  constructor
  · rw [h.finish.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same,StackSlots.other]
    simp only [h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [h.finish.2.2.2,h.slots.2.1,h.finish.1.1,h.slots.1.1]
    simp (disch := decide +kernel) only [slotMem,StackSlots.same]
    simp only [h.slots.2.2.2,h.slots.1.2.2.2.2.2.2.2.1,h.strides.1.2.2.2.2.2.2.2.1,h.strides.2.2.2.1,h.strides.2.2.2.2.1,h.strides.2.2.2.2.2,h.payload.2.2.2.2.2.1,args.scratch,h.payload.2.2.2.2.2.2.2.1,args.count,BitVec.ofNat_add,BitVec.ofNat_mul]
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
