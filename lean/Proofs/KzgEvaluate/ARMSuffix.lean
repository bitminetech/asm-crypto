import Proofs.KzgEvaluate.ARMCore
import Proofs.KzgEvaluate.ARMPrelude

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.Kzg.Evaluate.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ChaCha20.ARM64 (execute)

variable {c d : Context} {s t u v : State}

structure Suffix (c : Context) (s t : State) (es : List InstructionObservation) : Prop where
  path : c.Path s es t
  result : Result c.entry t

def suffixCost (c : Context) := 1 + coreCost c + 16

theorem suffix_pair (a : ReturnedDomain c s) (b : ReturnedDomain d t) (same : Public c d)
    (point : c.point = d.point) (i : Inputs c) (j : Inputs d) (l : Link c) (r : Link d)
    (linkEq : c.entry.readReg64 .lr = d.entry.readReg64 .lr) : ∃ u v es, Suffix c s u es ∧ Suffix d t v es ∧ es.length ≤ suffixCost c := by
  obtain ⟨first,firstCount⟩ := seed_public same a b
  obtain ⟨pa,ha⟩ := a.begin i
  obtain ⟨pb,hb⟩ := b.begin j
  obtain ⟨u,v,es,px,py,x,y,n⟩ := core_pair ha hb same point
  have left : Answer c u := ⟨x.atEnd,x.output⟩
  have right : Answer d v := ⟨y.atEnd,y.output⟩
  obtain ⟨last,lastCount⟩ := exit_public same left right l r linkEq
  refine ⟨exitState u,exitState v,(seedEvents s ++ es) ++ decodedEvents leave u,
    ⟨(pa.append px).append (left.exit_path l),left.result l⟩,⟨?_,right.result r⟩,?_⟩
  · rw [first,last]
    exact (pb.append py).append (right.exit_path r)
  · rw [List.length_append,List.length_append,firstCount]
    exact Nat.add_le_add (Nat.add_le_add_left n 1) lastCount

end Crypto.Kzg.Evaluate.ARM64
