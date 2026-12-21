import Proofs.KzgVerifyCellKzgProofBatch.ARMCommitmentFinish

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open Arm64 (State)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate

variable {c : Context} {l : Layout} {v : Input} {s t u : State} {p : Prefix}
  {key : KZGCommitment} {x : Point}

open Entrance.Search (Permissions resumed)
open Entrance.Arrays (Keep)
open Crypto.KzgValidateG1.ARM64 (instructionBound)
open Crypto.ARM64.Imported (InstructionObservation)

structure Round where
  test : List InstructionObservation
  args : List InstructionObservation
  body : List InstructionObservation
  tail : List InstructionObservation

def Round.length (r : Round) := r.test.length + r.args.length + r.body.length + r.tail.length

def allowance (_c : Context) (n : Nat) := instructionBound + 80 + 33 * n

structure Active (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix) (s : State) : Prop where
  here : Here c l v t p s
  rights : Permissions l v (stack t) s.mem

inductive Step (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix) (s : State) :
    Round → Option KZGCommitment → State → Prop where
  | more {test args body u tail key} (visit : Visit c l v t p s test args body u)
      (post : Post c u)
      (run : Entrance.Blocks.Path c u tail (resumed p.keys key u))
      (keep : Keep s (resumed p.keys key u))
      (next : Active c l v t (p.push key) (resumed p.keys key u)) :
      Step c l v t p s ⟨test,args,body,tail⟩ (some key) (resumed p.keys key u)
  | bad {test args body u tail} (visit : Visit c l v t p s test args body u)
      (post : Post c u)
      (run : Entrance.Blocks.Path c u tail (Entrance.Rows.rejected false u))
      (failed : Reject c false u) (err : reference v = (13,none)) :
      Step c l v t p s ⟨test,args,body,tail⟩ none (Entrance.Rows.rejected false u)

theorem Visit.bound {test args body} (h : Visit c l v t p s test args body u)
    (tail : List InstructionObservation) (n : tail.length ≤ 36 + 33 * p.size) :
    (Round.mk test args body tail).length ≤ allowance c v.commitments.size := by
  have count : args.length = 8 := h.segment.count
  have lt := h.invoke.lt
  have max := h.segment.bounded
  simp only [Round.length,allowance,h.length,count]
  omega

theorem Visit.step {w z y : State} {test args body}
    (h : Visit c l v t p s test args body u)
    (g : Visit c l v w p z test args body y)
    (same : stack t = stack w)
    (a : Permissions l v (stack t) s.mem) (b : Permissions l v (stack w) z.mem)
    (left : Post c u) (right : Post c y) :
    ∃ r signal out last, Round.length r ≤ allowance c v.commitments.size ∧
      Step c l v t p s r signal out ∧ Step c l v w p z r signal last := by
  rcases h.finish g same a b left right with
    ⟨key,log,l,r,n,first,second,keep,also,ra,rb⟩ | ⟨log,l,r,n,fail,err,ref⟩
  · exact ⟨_,some key,_,_,h.bound log n,
      .more h left l keep ⟨first,ra⟩,.more g right r also ⟨second,rb⟩⟩
  · exact ⟨_,none,_,_,h.bound log (by omega),.bad h left l fail ref,.bad g right r err ref⟩

#print axioms Visit.bound
#print axioms Visit.step
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Commitments
