import Proofs.KzgVerifyCellKzgProofBatch.X86CommitmentFinish

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate

variable {c : Context} {l : Layout} {v : Input} {s t u : Cpu} {p : Prefix}
  {key : KZGCommitment} {x : Point}

open Entrance.Search (Permissions resumed)
open Entrance.Arrays (Keep)
open Crypto.KzgValidateG1.X86_64 (instructionBound)
open Crypto.X86_64 (Event)

structure Round where
  test : List Event
  args : List Event
  body : List Event
  tail : List Event

def Round.length (r : Round) := r.test.length + r.args.length + r.body.length + r.tail.length

def allowance (c : Context) (n : Nat) := instructionBound c.adx + 80 + 42 * n

structure Active (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix) (s : Cpu) : Prop where
  here : Here c l v t p s
  rights : Rights c l v (stack t)

inductive Step (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix) (s : Cpu) :
    Round → Option KZGCommitment → Cpu → Prop where
  | more {test args body u tail key} (visit : Visit c l v t p s test args body u)
      (post : Post c u)
      (run : Entrance.Search.Spill.Path c u tail (resumed p.keys key u))
      (keep : Keep s (resumed p.keys key u))
      (next : Active c l v t (p.push key) (resumed p.keys key u)) :
      Step c l v t p s ⟨test,args,body,tail⟩ (some key) (resumed p.keys key u)
  | bad {test args body u tail} (visit : Visit c l v t p s test args body u)
      (post : Post c u)
      (run : Entrance.Rows.Path c u tail (Entrance.Rows.rejected false u))
      (failed : Reject c false u) (err : reference v = (13,none)) :
      Step c l v t p s ⟨test,args,body,tail⟩ none (Entrance.Rows.rejected false u)

theorem Visit.bound {test args body} (h : Visit c l v t p s test args body u)
    (tail : List Event) (n : tail.length ≤ 51 + 42 * p.size) :
    (Round.mk test args body tail).length ≤ allowance c v.commitments.size := by
  have count : args.length = 5 := h.segment.count
  have lt := h.invoke.lt
  have max := h.segment.bounded
  simp only [Round.length,allowance,h.length,count]
  omega

theorem Visit.step {w z y : Cpu} {test args body}
    (h : Visit c l v t p s test args body u)
    (g : Visit c l v w p z test args body y)
    (same : stack t = stack w)
    (a : Rights c l v (stack t)) (b : Rights c l v (stack w))
    (left : Post c u) (right : Post c y) :
    ∃ r signal out last, Round.length r ≤ allowance c v.commitments.size ∧
      Step c l v t p s r signal out ∧ Step c l v w p z r signal last := by
  rcases h.finish g same a b left right with
    ⟨key,log,l,r,n,first,second,keep,also⟩ | ⟨log,l,r,n,fail,err,ref⟩
  · exact ⟨_,some key,_,_,h.bound log n,
      .more h left l keep ⟨first,a⟩,.more g right r also ⟨second,b⟩⟩
  · exact ⟨_,none,_,_,h.bound log (by omega),.bad h left l fail ref,.bad g right r err ref⟩

#print axioms Visit.bound
#print axioms Visit.step
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
