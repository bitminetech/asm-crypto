import Proofs.KzgVerifyCellKzgProofBatch.X86PointSaved
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchOuter

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open X86
open Crypto.X86_64 (byteView)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open Crypto.BlsMillerLoop (Stack)
open PointRow (make)

variable {r : PointRow} {c : Context} {s u t : Cpu} {l : Layout} {v : Input}
  {proof : Bool} {i d : Nat}

theorem Segment.gate {args body} {ok : Bool} (walk : Segment r c s args body u)
    (image : Installed c u)
    (target : canonical (u.rip + delta (row r)) = true)
    (rights : Grants c (row r) .resultTest u)
    (code : u.regs.get .rax = if ok then 0 else 5) :
    Return c (row r) ok u := by
  have pc : link r c.base = c.base + BitVec.ofNat 64 (offset (row r) .resultTest) := by
    cases tag : r.proof <;> simp only [link,row,tag] <;> rfl
  have rawEq : raw (row r) = 5 := by
    cases tag : r.proof <;> simp [row,tag,raw]
  rw [← rawEq] at code
  exact ⟨walk.pc.trans pc,image,code,walk.result.abi.live,target,rights⟩

theorem Segment.decoded {args body}
    (walk : Segment (make l v proof i d) c s args body u)
    (h : Start (make l v proof i d) c s)
    (b : Bindings l v t s d) (space : l.Space v (Entrance.stack t)) (le : d ≤ i)
    (ok : Ready v) (data : l.Contents v (byteView s.mem)) (lt : i < v.commitments.size) :
    PointResult (if proof then v.proofs[i]'(lt.trans_eq ok.proofs.symm) else v.commitments[i])
      (make l v proof i d).output.base (byteView u.mem) (u.regs.get .rax) := by
  rw [← PointRow.input_bytes data ok proof lt d]
  apply walk.value h (PointRow.make_valid space.valid ok proof lt le)
  rw [b.sp]
  exact fun p hit => separate space p ⟨Stack.link_in space.room p hit.1,hit.2⟩

#print axioms Segment.gate
#print axioms Segment.decoded
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
