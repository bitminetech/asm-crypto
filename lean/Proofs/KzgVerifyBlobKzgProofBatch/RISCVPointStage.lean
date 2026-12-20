import Proofs.KzgVerifyBlobKzgProofBatch.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {base : Address} {p : Placement} {s u : CPU}

open Crypto.KzgValidateG1.RISCV64 (scopeAt Execution)
open Crypto.BlsCoreVerify.RISCV64.Stages (Allowed keyAfter key_outside)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (resumed result)


open EthLib.Cryptography.Kzg (Bytes48)

inductive Stage (r : PointRow) (p : Placement) (base : Address) (s : CPU) :
    List (List Crypto.RISCV64.Access) → List KzgValidateG1.RISCV64.Event → CPU → Prop where
  | call {args body t} (start : Start r p base s)
      (valid : r.Valid) {sc : Crypto.Baseline.BorrowScope} {ctx : Ambient sc}
      {tick : Nat} {x : CPU} {m f}
      (actual : Start r p base x)
      (site : PointSite (target base) (launch r.proof p base x))
      (inc : Included (scopeAt (target base) (launch r.proof p base x)) sc)
      (live : Live sc m (launch r.proof p base s) (launch r.proof p base x))
      (run : Segment r p base x (nested ctx inc tick).schedule m args body f t) :
      Stage r p base s args body
        (keyAfter (scopeAt (target base) (launch r.proof p base x)) (launch r.proof p base s) t)

theorem Stage.post {args body} (h : Stage r p base s args body u) :
    u.pc = link r base ∧
    PointResult (r.read s.mem) r.output.base u.mem (u.reg 10#5) ∧
    ∀ q, r.scratch.Contains q → ¬r.output.Contains q → u.mem.cells q = s.mem.cells q := by
  cases h with
  | call start valid actual site inc live run =>
    obtain ⟨_,_,_,result,frame⟩ := run.resume actual valid site inc live
    refine ⟨run.pc,?_,?_⟩
    · rw [← start.bytes]
      refine ⟨result.status,?_⟩
      rw [← start.enter.2.1.out]
      exact result.point
    · rw [start.enter.2.2.2] at frame
      exact frame

theorem Stage.column {args body} {b : BlobRow} {src : Region} {proof : Bool} {c : Bytes48}
    (h : Stage (b.point src proof) p base s args body u)
    (read : (b.point src proof).read s.mem = c) :
    let dest := (if proof then Column.pg else Column.cg).cell b.scratch b.count b.index
    PointResult c dest.base u.mem (u.reg 10#5) ∧ Limited b dest s.mem u.mem := by
  obtain ⟨_,value,frame⟩ := h.post
  rw [read,Column.point_output] at value
  rw [Column.point_output] at frame
  exact ⟨value,frame⟩

#print axioms Stage.post
#print axioms Stage.column
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
