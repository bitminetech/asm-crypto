import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceCode

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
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


def cpu (k : Part) (s : Cpu) := execute (block k) s
def log (k : Part) (s : Cpu) : Events := eventsFor (block k) s

structure Step (ctx : Context) (k : Part) (s : Cpu) : Prop where
  pc : s.rip = ctx.base + BitVec.ofNat 64 (offset k)
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  image : loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  code : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth
  ready : Ready ctx.auth s (block k)

variable {ctx : Context} {k : Part} {s t : Cpu}

theorem Step.run (h : Step ctx k s) :
    LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (log k s) (cpu k s) := by
  obtain ⟨_,path,_,obs⟩ := Block.replay_sequence (off := offset k) (ops := block k)
    (placed k ctx.adx h.profile) h.pc h.code h.image h.ready
  rw [obs] at path
  exact path

def count : Part → Nat
  | .save => 11
  | .capacity => 5
  | .keys => 2
  | .proofs => 2
  | .short => 9
  | .bad => 9

theorem length (k : Part) (s : Cpu) : (log k s).length = count k := by
  cases k <;> rfl

#print axioms Step.run
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
