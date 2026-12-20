import Proofs.KzgValidateG1.RISCVSerial
import Proofs.KzgVerifyKzgProof.Decode
import Proofs.KzgVerifyKzgProof.RISCVInvoke

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable (p : Entry l v base a) (h : Launched l v base a s c)

include h in
theorem Launched.point_stack : KzgValidateG1.RISCV64.fullStack s = stackRegion (stack a).child 2880 := by
  unfold KzgValidateG1.RISCV64.fullStack
  rw [h.sp]
  rfl

include h in
theorem Launched.point_input (q : c.point) : BlsKeyValidatePoint.RISCV64.callerInput s = l.source c.source := by
  change (⟨s.reg 10#5,48⟩ : Region) = _
  rcases q with rfl | rfl <;> rw [h.actual.1] <;> rfl

include h in
theorem Launched.point_output (q : c.point) :
    KzgValidateG1.RISCV64.output s = l.worker.slot c.slot := by
  rw [VerifyImpl.Layout.at_slot]
  change (⟨s.reg 11#5,144⟩ : Region) = _
  rcases q with rfl | rfl <;> rw [h.actual.2] <;> rfl

include h p in
theorem Launched.point_bytes (q : c.point) : BlsG1Uncompress.RISCV64.callerBytes s = c.encoded v := by
  have old := h.step.trail.data p.inputs p.data.data
  have read := Phase.input_point q old
  rw [← h.point_input q] at read
  rw [BlsG1Uncompress.ARM64.read_word_bytes] at read
  exact read

include h p in
theorem Launched.point_room : 2880 ≤ (s.reg 2#5).toNat := by
  rw [h.sp]
  exact Nat.le_trans (by change 2880 ≤ 4064;decide) (Stack.available p.inputs.room)

include h p in
theorem Launched.point_away (q : c.point) :
    (KzgValidateG1.RISCV64.fullStack s).Disjoint (KzgValidateG1.RISCV64.output s) := by
  rw [h.point_stack,h.point_output q]
  exact p.inputs.child_slot h.step.room (by change 2880 ≤ 4064;decide) c

#print axioms Launched.point_stack
#print axioms Launched.point_input
#print axioms Launched.point_output
#print axioms Launched.point_bytes
#print axioms Launched.point_room
#print axioms Launched.point_away

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
