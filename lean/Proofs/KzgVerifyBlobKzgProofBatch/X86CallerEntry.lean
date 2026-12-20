import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerStack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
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


open Crypto.Kzg.BatchImages.X86_64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchImages (BlobCount)
open Crypto.Kzg.BatchImages.X86_64 (listCount capacity)
open Crypto.Kzg.BatchImages.X86_64.Lengths (value n site)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Kzg.BatchResult (required)
open Initialize (frame saveInputs)
open Crypto.X86_64 (byteView byteView_read64)

structure Arguments (l : Caller.Layout) (s : Cpu) : Prop where
  cfg : s.regs.get .rdi = l.settings
  blobs : s.regs.get .rsi = l.blobs.area.base
  keys : s.regs.get .rdx = l.commitments.area.base
  proofs : s.regs.get .rcx = l.proofs.area.base
  scratch : s.regs.get .r8 = l.work
  out : s.regs.get .r9 = l.valid

structure Access (ctx : Context) (v : Input) (s : Cpu) : Prop extends Save ctx s where
  small : canonical (ctx.base + 2288#64) = true
  mismatch : canonical (ctx.base + 2308#64) = true
  target : canonical ((pushedMemory s 6).readSize .q (s.regs.get .rsp)) = true
  access : Grant ctx .capacity (cpu .save s)
  smallExit : v.capacity < required v.blobs.size → Grant ctx (exitPart true) (afterCapacity (cpu .save s))
  keyAccess : required v.blobs.size ≤ v.capacity → Grant ctx (part false) (afterCapacity (cpu .save s))
  keyExit : required v.blobs.size ≤ v.capacity → v.commitments.size ≠ v.blobs.size →
    Grant ctx (exitPart false) (afterKeys (cpu .save s))
  proofAccess : required v.blobs.size ≤ v.capacity → v.commitments.size = v.blobs.size →
    Grant ctx (part true) (afterKeys (cpu .save s))
  proofExit : required v.blobs.size ≤ v.capacity → v.commitments.size = v.blobs.size →
    v.proofs.size ≠ v.blobs.size → Grant ctx (exitPart false) (afterProofs (cpu .save s))

variable {ctx : Context} {l : Caller.Layout} {v : Input} {s t : Cpu}

theorem Access.entryProof (h : Access ctx v s) (args : Arguments l s)
    (space : Caller.Space l v (frame s)) (data : Caller.Contents l v (byteView s.mem)) :
    Entry ctx v s := by
  have inputs := saveInputs space data
  refine ⟨⟨h.toSave,space.valid.extent,?_,?_,?_,?_,h.toSave.run.keeps_code h.code h.image,
    h.small,h.mismatch,h.target⟩,
    h.access,h.smallExit,h.keyAccess,h.keyExit,h.proofAccess,h.proofExit⟩
  · rw [listCount,args.blobs,byteView_read64]
    exact inputs.blobs.countField
  · rw [args.scratch,byteView_read64]
    exact inputs.size
  · rw [args.keys,byteView_read64]
    exact inputs.commitments.countField
  · rw [args.proofs,byteView_read64]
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
