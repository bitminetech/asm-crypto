import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerStack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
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

open Crypto.Kzg.BatchImages.RISCV64 (startCode ops reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchImages (BlobCount)
open Crypto.Kzg.BatchImages.RISCV64 (listCount capacity)
open Crypto.Kzg.BatchImages.RISCV64.Lengths (value n site)
open Crypto.Kzg.BatchImages.RISCV64 (stackMemory)
open Crypto.Kzg.BatchResult (required)
open Initialize (frame saveInputs)

structure Arguments (l : Caller.Layout) (s : CPU) : Prop where
  cfg : s.reg 10 = l.settings
  blobs : s.reg 11 = l.blobs.area.base
  keys : s.reg 12 = l.commitments.area.base
  proofs : s.reg 13 = l.proofs.area.base
  scratch : s.reg 14 = l.work
  out : s.reg 15 = l.valid

structure Access (ctx : Context) (v : Input) (s : CPU) : Prop extends Save ctx s where

  access : Grant .capacity (cpu .save s)
  smallExit : v.capacity < required v.blobs.size → Grant (exitPart true) (afterCapacity (cpu .save s))
  keyAccess : required v.blobs.size ≤ v.capacity → Grant (part false) (afterCapacity (cpu .save s))
  keyExit : required v.blobs.size ≤ v.capacity → v.commitments.size ≠ v.blobs.size →
    Grant (exitPart false) (afterKeys (cpu .save s))
  proofAccess : required v.blobs.size ≤ v.capacity → v.commitments.size = v.blobs.size →
    Grant (part true) (afterKeys (cpu .save s))
  proofExit : required v.blobs.size ≤ v.capacity → v.commitments.size = v.blobs.size →
    v.proofs.size ≠ v.blobs.size → Grant (exitPart false) (afterProofs (cpu .save s))

variable {ctx : Context} {l : Caller.Layout} {v : Input} {s t : CPU}

theorem Access.entryProof (h : Access ctx v s) (args : Arguments l s)
    (space : Caller.Space l v (frame s)) (data : Caller.Contents l v s.mem) :
    Entry ctx v s := by
  have inputs := saveInputs space data
  have code := Placed.keeps_code h.toSave.run h.code h.entry
  refine ⟨⟨h.toSave,space.valid.extent,?_,?_,?_,?_,code.1,code.2⟩,
    h.access,h.smallExit,h.keyAccess,h.keyExit,h.proofAccess,h.proofExit⟩
  · rw [listCount,args.blobs]
    exact inputs.blobs.countField
  · rw [args.scratch]
    exact inputs.size
  · rw [args.keys]
    exact inputs.commitments.countField
  · rw [args.proofs]
    exact inputs.proofs.countField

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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
