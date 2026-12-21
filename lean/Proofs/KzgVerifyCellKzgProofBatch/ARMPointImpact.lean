import Proofs.KzgVerifyCellKzgProofBatch.ARMPointWrites
import Proofs.KzgVerifyCellKzgProofBatch.ARMPointBound
import Proofs.KzgVerifyCellKzgProofBatch.TableImpact

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
open Entrance.Blocks (Context)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.KzgValidateG1.ARM64 (stack)
open Arm64 (State)

variable {r : PointRow} {c : Context} {s u t : State}

theorem Segment.impact {args body} (walk : Segment r c s args body u) (h : Start r c s)
    (sp : s.sp = (Entrance.stack t).body) :
    Table.Impact (Entrance.stack t) 2736 r s.mem u.mem := by
  obtain ⟨entry,st,mem⟩ := h.enter
  have eq : stack (launch r c s) =
      stackRegion (Entrance.stack t).child 2736 := by
    unfold stack
    rw [st,sp]
    simp [stackRegion,Crypto.BlsMillerLoop.Stack.child,Entrance.stack]
  refine ⟨by change 2736 ≤ 3856; decide,?_⟩
  intro q away _ out
  rw [← eq] at away
  rw [← entry.destination] at out
  have e := walk.result.frame q away (.inr out)
  rwa [mem] at e

#print axioms Segment.impact
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
