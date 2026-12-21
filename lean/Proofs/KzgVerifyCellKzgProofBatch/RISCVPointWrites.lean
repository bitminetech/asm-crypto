import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointResult
import Proofs.KzgVerifyBlobKzgProof.RISCVPointLive

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

open Entrance.Blocks (Context Path)
open Entrance.Rows
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {c : Context} {s u : CPU}

open Crypto.KzgValidateG1.RISCV64 (scopeAt Execution)
open Crypto.BlsCoreVerify.RISCV64.Stages (Allowed keyAfter key_outside)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (resumed result)

theorem Segment.resume {sc : Crypto.Baseline.BorrowScope} {ctx : Ambient sc} {tick : Nat}
    {m args body f} {a : CPU}
    (h : Start r c s) (v : r.Valid)
    (site : PointSite (target c.base) (launch r c s))
    (inc : Included (scopeAt (target c.base) (launch r c s)) sc)
    (z : Live sc m a (launch r c s))
    (walk : Segment r c s (nested ctx inc tick).schedule m args body f u) :
    let out := keyAfter (scopeAt (target c.base) (launch r c s)) a u
    Execution ctx.schedule tick m (launch r c s) body f u ∧
    Live sc f out u ∧ Allowed sc (body.map Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.row) ∧
    KzgValidateG1.RISCV64.Result (target c.base) a out ∧
    ∀ q, r.scratch.Contains q → ¬r.output.Contains q → out.mem.cells q = a.mem.cells q := by
  have entry := h.enter.1
  obtain ⟨path,live,rights⟩ := resumed inc z walk.callRun
  refine ⟨path,live,rights,result (entry.resources v site) z.agree inc walk.callRun.value,?_⟩
  intro q inside away
  apply key_outside
  rintro (st|dst)
  · exact entry.frame.away q ⟨st,inside⟩
  · rw [entry.destination] at dst
    exact away dst

#print axioms Segment.resume
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
