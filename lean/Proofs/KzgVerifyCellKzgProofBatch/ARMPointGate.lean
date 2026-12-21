import Proofs.KzgVerifyCellKzgProofBatch.ARMPointSaved
import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchOuter

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Arm64 (State)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)
open Crypto.BlsMillerLoop (Stack)
open PointRow (make)

variable {r : PointRow} {c : Context} {s u t : State} {l : Layout} {v : Input}
  {proof : Bool} {i d : Nat}

theorem Segment.gate {args body} {ok : Bool} (walk : Segment r c s args body u)
    (image : Installed c u)
    (code : u.readReg64 .x0 = if ok then 0 else 5) :
    Return c (row r) ok u := by
  have pc : link r c.base = c.base + BitVec.ofNat 64 (offset (row r) .resultTest) := by
    cases tag : r.proof <;> simp only [link,row,tag] <;> rfl
  have rawEq : raw (row r) = 5 := by
    cases tag : r.proof <;> simp [row,tag,raw]
  rw [← rawEq] at code
  exact ⟨walk.pc.trans pc,image,code,walk.result.live⟩

theorem Segment.decoded {args body}
    (walk : Segment (make l v proof i d) c s args body u)
    (h : Start (make l v proof i d) c s)
    (ok : Ready v) (data : l.Contents v s.mem) (lt : i < v.commitments.size) :
    PointResult (if proof then v.proofs[i]'(lt.trans_eq ok.proofs.symm) else v.commitments[i])
      (make l v proof i d).output.base u.mem (u.readReg64 .x0) := by
  rw [← PointRow.input_bytes data ok proof lt d]
  exact walk.value h

#print axioms Segment.gate
#print axioms Segment.decoded
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
