import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeOps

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

def cpu (s : Cpu) := execute ops s
def log (s : Cpu) : Events := eventsFor ops s

structure Step (ctx : Context) (s : Cpu) : Prop where
  pc : s.rip = ctx.base + BitVec.ofNat 64 (start)
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  image : loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  code : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth
  ready : Ready ctx.auth s ops

variable {ctx : Context} {s t : Cpu}

theorem Step.run (h : Step ctx s) :
    LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (log s) (cpu s) := by
  obtain ⟨_,path,_,obs⟩ := Block.replay_sequence (off := start) (ops := ops)
    (linked ctx.adx h.profile) h.pc h.code h.image h.ready
  rw [obs] at path
  exact path

private theorem size (code : List Instr) (s : Cpu) : (eventsFor code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons op rest ih => rw [eventsFor,List.length_cons,ih,List.length_cons]

theorem length (s : Cpu) : (log s).length = 31 := by
  rw [log,size]
  rfl

#print axioms Step.run
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
