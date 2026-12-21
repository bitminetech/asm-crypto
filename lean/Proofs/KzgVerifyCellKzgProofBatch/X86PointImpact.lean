import Proofs.KzgVerifyCellKzgProofBatch.X86PointWrites
import Proofs.KzgVerifyCellKzgProofBatch.X86PointBound
import Proofs.KzgVerifyCellKzgProofBatch.TableImpact

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
open Entrance.Blocks (Context)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.KzgValidateG1.X86_64 (workStack)
open X86
open Crypto.X86_64 (byteView byteView_write64)

variable {r : PointRow} {c : Context} {s u t : Cpu}

theorem Segment.impact {args body} (walk : Segment r c s args body u) (h : Start r c s)
    (sp : s.regs.get .rsp = (Entrance.stack t).body) :
    Table.Impact (Entrance.stack t) 2568 r (byteView s.mem) (byteView u.mem) := by
  obtain ⟨entry,st,mem⟩ := h.enter
  have eq : workStack (launch r c s) =
      stackRegion (Entrance.stack t).child 2568 := by
    unfold workStack
    rw [st,sp]
    rfl
  refine ⟨by change 2568 ≤ 3688; decide,?_⟩
  intro q away linkAway out
  rw [← eq] at away
  rw [← entry.destination] at out
  have e := walk.result.frame q away (.inr out)
  have push := BlsPairingCheck.outside_store (byteView s.mem) (link r c.base)
    h.frame.linkValid q (by rw [sp]; exact linkAway)
  refine Eq.trans ?_ push
  rw [← byteView_write64,← mem]
  exact congrArg (fun b => some (none,b)) e

#print axioms Segment.impact
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
