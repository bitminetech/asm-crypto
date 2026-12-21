import Proofs.KzgVerifyCellKzgProofBatch.RISCVCommitmentFinish

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)

variable {c : Context} {l : Layout} {v : Input} {s t u : CPU} {p : Prefix}
  {key : KZGCommitment} {x : Point}

open Entrance.Search (Permissions resumed)
open Entrance.Arrays (Keep)
open Crypto.KzgValidateG1.RISCV64 (instructionBound Event scopeAt)
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.RISCV64.SailPort

structure Round where
  test : List (List Access)
  args : List (List Access)
  body : List Event
  tail : List (List Access)

def Round.length (r : Round) := r.test.length + r.args.length + r.body.length + r.tail.length

def allowance (_c : Context) (n : Nat) := instructionBound + 80 + 64 * n

structure Active (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix) (s : CPU) : Prop where
  here : Here c l v t p s
  rights : Permissions l v (stack t) s.mem

inductive Step (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix) (s : CPU) :
    Round → Option KZGCommitment → CPU → Prop where
  | more {env m test args body f u tail key} (visit : Visit c l v t p s env m test args body f u)
      (post : Post c (after (keyRow l v p) c (tested .commitments s) u))
      (run : Entrance.Blocks.Path c (after (keyRow l v p) c (tested .commitments s) u) tail (resumed p.keys key (after (keyRow l v p) c (tested .commitments s) u)))
      (keep : Keep s (resumed p.keys key (after (keyRow l v p) c (tested .commitments s) u)))
      (next : Active c l v t (p.push key) (resumed p.keys key (after (keyRow l v p) c (tested .commitments s) u))) :
      Step c l v t p s ⟨test,args,body,tail⟩ (some key) (resumed p.keys key (after (keyRow l v p) c (tested .commitments s) u))
  | bad {env m test args body f u tail} (visit : Visit c l v t p s env m test args body f u)
      (post : Post c (after (keyRow l v p) c (tested .commitments s) u))
      (run : Entrance.Blocks.Path c (after (keyRow l v p) c (tested .commitments s) u) tail (Entrance.Rows.rejected false (after (keyRow l v p) c (tested .commitments s) u)))
      (failed : Reject c false (after (keyRow l v p) c (tested .commitments s) u)) (err : reference v = (13,none)) :
      Step c l v t p s ⟨test,args,body,tail⟩ none (Entrance.Rows.rejected false (after (keyRow l v p) c (tested .commitments s) u))

theorem Visit.bound {env m test args body f} (h : Visit c l v t p s env m test args body f u)
    (tail : List (List Access)) (n : tail.length ≤ 69 + 64 * p.size) :
    (Round.mk test args body tail).length ≤ allowance c v.commitments.size := by
  have count : args.length = 10 := h.segment.count
  have lt := h.invoke.lt
  have max := h.segment.bounded
  simp only [Round.length,allowance,h.length,count]
  omega

theorem Visit.step {w z y : CPU} {env m test args body f envT n j}
    (h : Visit c l v t p s env m test args body f u)
    (g : Visit c l v w p z envT n test args body j y)
    (same : stack t = stack w)
    (a : Permissions l v (stack t) s.mem) (b : Permissions l v (stack w) z.mem)
    (left : Post c (after (keyRow l v p) c (tested .commitments s) u)) (right : Post c (after (keyRow l v p) c (tested .commitments z) y)) :
    ∃ r signal out last, Round.length r ≤ allowance c v.commitments.size ∧
      Step c l v t p s r signal out ∧ Step c l v w p z r signal last := by
  rcases h.finish g same a b left right with
    ⟨key,log,l,r,n,first,second,keep,also,ra,rb⟩ | ⟨log,l,r,n,fail,err,ref⟩
  · exact ⟨_,some key,_,_,h.bound log n,
      .more h left l keep ⟨first,ra⟩,.more g right r also ⟨second,rb⟩⟩
  · exact ⟨_,none,_,_,h.bound log (by omega),.bad h left l fail ref,.bad g right r err ref⟩

#print axioms Visit.bound
#print axioms Visit.step
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
