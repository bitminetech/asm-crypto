import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerStack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.ARM64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchImages (BlobCount)
open Crypto.Kzg.BatchImages.ARM64 (listCount capacity)
open Crypto.Kzg.BatchImages.ARM64.Lengths (value n site)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Kzg.BatchResult (required)
open Initialize (frame saveInputs)

structure Arguments (l : Caller.Layout) (s : State) : Prop where
  cfg : s.readReg64 .x0 = l.settings
  blobs : s.readReg64 .x1 = l.blobs.area.base
  keys : s.readReg64 .x2 = l.commitments.area.base
  proofs : s.readReg64 .x3 = l.proofs.area.base
  scratch : s.readReg64 .x4 = l.work
  out : s.readReg64 .x5 = l.valid

structure Access (ctx : Context) (_v : Input) (s : State) : Prop extends Save ctx s where
  capRead : (frameMem s 96).canRead (s.readReg64 .x4) 8 = true
  keyRead : (frameMem s 96).canRead (s.readReg64 .x2 + 16) 8 = true
  proofRead : (frameMem s 96).canRead (s.readReg64 .x3 + 16) 8 = true
  restore : ∀ i : Fin 12, (frameMem s 96).canRead
    (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

variable {ctx : Context} {l : Caller.Layout} {v : Input} {s t : State}

theorem Access.entryProof (h : Access ctx v s) (args : Arguments l s)
    (space : Caller.Space l v (frame s)) (data : Caller.Contents l v s.mem) :
    Entry ctx v s := by
  have inputs := saveInputs space data
  refine ⟨⟨h.toSave,space.valid.extent,?_,?_,?_,?_,?_,h.capRead,h.keyRead,h.proofRead,h.restore⟩⟩
  · rw [listCount,args.blobs]
    exact inputs.blobs.countField
  · rw [args.scratch]
    exact inputs.size
  · rw [args.keys]
    exact inputs.commitments.countField
  · rw [args.proofs]
    exact inputs.proofs.countField
  · have image := h.toSave.run.keeps_code h.image
    rw [h.toSave.preserves.mem] at image
    exact image

theorem parameters_of_capture (args : Arguments l s) (h : Entry ctx v s)
    (eq : snapshot t = captured s) : Initialize.Parameters l v t := by
  have size : listCount s = BitVec.ofNat 64 v.blobs.size := by simp [← h.blobs]
  exact ⟨(congrArg Snapshot.cfg eq).trans args.cfg,
    (congrArg Snapshot.blobs eq).trans args.blobs,
    (congrArg Snapshot.keys eq).trans args.keys,
    (congrArg Snapshot.proofs eq).trans args.proofs,
    (congrArg Snapshot.scratch eq).trans args.scratch,
    (congrArg Snapshot.out eq).trans args.out,
    (congrArg Snapshot.n eq).trans size⟩

#print axioms Access.entryProof
#print axioms parameters_of_capture
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
