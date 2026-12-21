import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointSaved
import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchOuter

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Crypto.RISCV64 (CPU)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.BlsMillerLoop (Stack)
open PointRow (make)

variable {r : PointRow} {c : Context} {s u t : CPU} {l : Layout} {v : Input}
  {proof : Bool} {i d : Nat}

theorem Segment.gate {env m args body f} {ok : Bool} (walk : Segment r c s env m args body f u)
    (image : Installed c (after r c s u))
    (code : u.reg 10 = if ok then 0 else 5) :
    Return c (row r) ok (after r c s u) := by
  have pc : link r c.base = c.base + BitVec.ofNat 64 (offset (row r) .resultTest) := by
    cases tag : r.proof <;> simp only [link,row,tag] <;> rfl
  have rawEq : raw (row r) = 5 := by
    cases tag : r.proof <;> simp [row,tag,raw]
  rw [← rawEq] at code
  exact ⟨walk.pc.trans pc,image,code⟩

open Crypto.KzgValidateG1.RISCV64 (readPoint_eq scopeAt)
open Crypto.BlsCoreVerify.RISCV64.Stages (key_inside)

theorem Segment.retained {env m args body f} (walk : Segment r c s env m args body f u)
    (h : Start r c s) (v : r.Valid) (site : PointSite (target c.base) (launch r c s)) :
    PointResult (r.read s.mem) r.output.base (after r c s u).mem (u.reg 10) := by
  have entry := h.enter.1
  have result := walk.value h
  refine ⟨result.1,fun p good => Eq.trans ?_ (result.2 p good)⟩
  rw [← entry.out]
  exact readPoint_eq (m := (after r c s u).mem) (n := u.mem) (entry.resources v site)
    (fun q hit => key_inside (small := scopeAt (target c.base) (launch r c s)) s u q (.inr hit))

theorem Segment.decoded {env m args body f}
    (walk : Segment (make l v proof i d) c s env m args body f u)
    (h : Start (make l v proof i d) c s)
    (valid : (make l v proof i d).Valid)
    (site : PointSite (target c.base) (launch (make l v proof i d) c s))
    (ok : Ready v) (data : l.Contents v s.mem) (lt : i < v.commitments.size) :
    PointResult (if proof then v.proofs[i]'(lt.trans_eq ok.proofs.symm) else v.commitments[i])
      (make l v proof i d).output.base (after (make l v proof i d) c s u).mem (u.reg 10) := by
  rw [← PointRow.input_bytes data ok proof lt d]
  exact walk.retained h valid site

#print axioms Segment.gate
#print axioms Segment.retained
#print axioms Segment.decoded
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
