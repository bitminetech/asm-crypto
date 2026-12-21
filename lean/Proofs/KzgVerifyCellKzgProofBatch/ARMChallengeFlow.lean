import Proofs.KzgVerifyCellKzgProofBatch.ARMHashFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
open Crypto.ARM64.Imported (InstructionObservation)
open Arm64 (State)
open Entrance.Blocks (Path)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : State} {v : Input} {l : Layout}
    {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Entrance.Challenge (Invocation Delivery)
open Crypto.Kzg.CellChallenge.ARM64.Qualified (Enough)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
variable {img : Image} {e f : Log}

theorem challengeBody {a : Enough img (hashBase ctx)} (accept : Contains child (Computing ctx img))
    (g : Rights ctx a.cpu) (h : a.SerialPath e t) (result : a.Result t) :
    Flow ctx child a.cpu e t := by
  obtain ⟨first,head,shaLog,tail,middle,rfl,gate,work,last⟩ := h.path
  have front := Fragment.linked (child := child) g gate
    (fun env {_ _ _} r => accept env (.challenge r))
  have main : Fragment ctx child first (head ++ shaLog) middle := by
    generalize head ++ shaLog = es at work ⊢
    cases work with
    | scalar _ path =>
      exact .linked front.next path (fun env {_ _ _} r => accept env (.challenge r))
    | fast speed path hash =>
      have start := Fragment.linked (child := child) front.next path
        (fun env {_ _ _} r => accept env (.challenge r))
      exact start.append (sha accept speed start.next hash last.first_running)
  have full := (front.append main).append (.linked main.next last
    (fun env {_ _ _} r => accept env (.challenge r)))
  have abi := result.abi
  exact ⟨⟨congrFun abi.nonvolatile 0,abi.vectors,fun bad => Bool.noConfusion bad,
    abi.fpsr,abi.threadPointer⟩,full.next,full.access,full.run⟩

theorem challenge {es} {h : Invocation ctx.place l v u p ys ps es s}
    {j : Delivery img h ctx.parent}
    (accept : Contains child (Computing ctx img)) (g : Rights ctx s)
    (r : Delivery.Segment j e f t) : Flow ctx child s (e ++ f) t := by
  have front := Flow.wrapper (child := child) g r.setup
  apply front.append
  rw [← j.machine]
  exact challengeBody (a := j.child) accept (by rw [j.machine]; exact front.next) r.body r.result

#print axioms challengeBody
#print axioms challenge
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
