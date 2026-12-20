import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerPair
import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationStack
import Proofs.KzgVerifyBlobKzgProofBatch.CallerChildren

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


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : Cpu} {v : Input} {e : Events}
open Crypto.X86_64 (byteView)
open Crypto.BlsMillerLoop (Unchanged)
variable {l : Caller.Layout}
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (stackRegion frame_base_end)
variable {i : Nat}

theorem Setup.pointFrame (h : Setup ctx l v s) (proof : Bool) :
    Validate.Frame (((l.buffers v).layout v i).row.point
      (if proof then (l.buffers v).proofs else (l.buffers v).commitments) proof) (frame s).child := by
  have fits : 2568 ≤ (frame s).depth := (by decide : 2568 ≤ 3688)
  exact ⟨fits.trans (Stack.available h.space.room),h.space.scratchChild fits,h.space.link⟩

theorem Setup.parseFrame (h : Setup ctx l v s) :
    Parse.Frame ((l.buffers v).layout v i).row (frame s).child := by
  have fits : 200 ≤ (frame s).depth := (by decide : 200 ≤ 3688)
  exact ⟨fits.trans (Stack.available h.space.room),h.space.scratchChild fits,
    h.space.childInput fits .blobs h.space.valid.blobs.inside⟩

theorem Setup.hashFrame (h : Setup ctx l v s) (ok : (l.buffers v).Valid v)
    (lt : i < v.blobs.size) :
    Hash.Ready ((l.buffers v).layout v i) (frame s).child 568 :=
  h.space.hash ok lt (by decide : 568 ≤ 3688)

theorem Setup.evalFrame (h : Setup ctx l v s)
    (align : (s.regs.get .rsp).toNat % 16 = 8) (stack : t.regs.get .rsp = (frame s).child) :
    520 ≤ (frame s).child.toNat ∧
    (Evaluate.X86_64.layoutAt t).low.toNat % 16 = 0 ∧
    (Evaluate.X86_64.layoutAt t).area.Disjoint (l.scratch v) := by
  have fits : 520 ≤ (frame s).depth := (by decide : 520 ≤ 3688)
  have room := fits.trans (Stack.available h.space.room)
  refine ⟨room,?_,?_⟩
  · change (t.regs.get .rsp - 120#64).toNat % 16 = 0
    rw [stack]
    have enough := h.space.room
    change 3848 ≤ (s.regs.get .rsp).toNat at enough
    change (s.regs.get .rsp - 152#64 - 8#64 - 120#64).toNat % 16 = 0
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
    have := (s.regs.get .rsp).isLt
    omega
  · change (stackRegion (t.regs.get .rsp) 520).Disjoint _
    rw [stack]
    exact h.space.scratchChild fits

#print axioms Setup.pointFrame
#print axioms Setup.parseFrame
#print axioms Setup.hashFrame
#print axioms Setup.evalFrame
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
