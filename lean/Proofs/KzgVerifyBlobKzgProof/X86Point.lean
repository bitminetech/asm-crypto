import Proofs.KzgValidateG1.X86Serial
import Proofs.KzgVerifyBlobKzgProof.Decode
import Proofs.KzgVerifyBlobKzgProof.X86Invoke

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)


open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable (p : Entry l v base fast auth a) (h : Launched l v base fast a s c)

include h in
theorem Launched.point_stack : KzgValidateG1.X86_64.workStack s = stackRegion (stack a).child 2568 := by
  unfold KzgValidateG1.X86_64.workStack
  rw [h.sp]
  rfl

include h in
theorem Launched.point_input (q : c.point) : BlsG1Uncompress.X86_64.callerInput s = l.source c.source := by
  change (⟨s.regs.get .rdi,48⟩ : Region) = _
  rcases q with rfl | rfl <;> rw [h.actual.1] <;> rfl

include h in
theorem Launched.point_output (q : c.point) :
    KzgValidateG1.X86_64.output s = l.worker.slot c.slot := by
  rw [VerifyImpl.Layout.at_slot]
  change (⟨s.regs.get .rsi,144⟩ : Region) = _
  rcases q with rfl | rfl <;> rw [h.actual.2] <;> rfl

include h p in
theorem Launched.point_bytes (q : c.point) : BlsG1Uncompress.X86_64.callerEncoded s = c.encoded v := by
  have old := h.step.trail.data p.inputs p.data.data
  have read := Phase.input_point q old
  rw [← h.point_input q] at read
  rw [BlsG1Uncompress.ARM64.read_word_bytes] at read
  exact read

include h p in
theorem Launched.point_room : 2568 ≤ (s.regs.get .rsp).toNat := by
  rw [h.sp]
  exact Nat.le_trans (by change 2568 ≤ 3752;decide) (Stack.available p.inputs.room)

include h p in
theorem Launched.point_away (q : c.point) :
    (KzgValidateG1.X86_64.workStack s).Disjoint (KzgValidateG1.X86_64.output s) := by
  rw [h.point_stack,h.point_output q]
  exact p.inputs.child_slot h.step.room (by change 2568 ≤ 3752;decide) c

#print axioms Launched.point_stack
#print axioms Launched.point_input
#print axioms Launched.point_output
#print axioms Launched.point_bytes
#print axioms Launched.point_room
#print axioms Launched.point_away

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
