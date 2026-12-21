import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointWrites
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointBound
import Proofs.KzgVerifyCellKzgProofBatch.TableImpact

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
open Entrance.Blocks (Context)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.KzgValidateG1.RISCV64 (scopeAt fullStack)
open Crypto.RISCV64 (CPU)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_outside)

variable {r : PointRow} {c : Context} {s u t : CPU}

noncomputable def after (r : PointRow) (c : Context) (s u : CPU) :=
  keyAfter (scopeAt (target c.base) (launch r c s)) s u

theorem Start.impact (h : Start r c s)
    (sp : s.reg 2 = (Entrance.stack t).body) :
    Table.Impact (Entrance.stack t) 2880 r s.mem (after r c s u).mem := by
  obtain ⟨entry,st,_⟩ := h.enter
  have eq : fullStack (launch r c s) =
      stackRegion (Entrance.stack t).child 2880 := by
    change (⟨(launch r c s).reg 2 - 2880#64,2880⟩ : Crypto.Baseline.Region) = _
    rw [st,sp]
    simp [stackRegion,Crypto.BlsMillerLoop.Stack.child,Entrance.stack]
  refine ⟨by change 2880 ≤ 3776; decide,?_⟩
  intro q away _ out
  rw [← eq] at away
  rw [← entry.destination] at out
  apply key_outside
  exact fun hit => hit.elim away out

#print axioms Start.impact
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
