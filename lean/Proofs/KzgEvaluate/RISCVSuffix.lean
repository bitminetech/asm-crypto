import Proofs.KzgEvaluate.RISCVCore
import Proofs.KzgEvaluate.RISCVPrelude

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

open Crypto.Kzg.Evaluate.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.RISCV64 (call_effect)

variable {c d : Context} {s t u v : CPU}

structure Suffix (c : Context) (s t : CPU) (es : List (List Access)) : Prop where
  path : c.Path s es t
  result : Result c.entry t

def suffixCost (c : Context) := 1 + coreCost c + 16

theorem suffix_pair (a : ReturnedDomain c s) (b : ReturnedDomain d t) (same : Public c d)
    (point : c.point = d.point) (i : Inputs c) (j : Inputs d) (l : Link c) (r : Link d) : ∃ u v es, Suffix c s u es ∧ Suffix d t v es ∧ es.length ≤ suffixCost c := by
  obtain ⟨first,firstCount⟩ := seed_public same a b
  obtain ⟨pa,ha⟩ := a.begin i
  obtain ⟨pb,hb⟩ := b.begin j
  obtain ⟨u,v,es,px,py,x,y,n⟩ := core_pair ha hb same point
  have left : Answer c u := ⟨x.atEnd,x.output⟩
  have right : Answer d v := ⟨y.atEnd,y.output⟩
  obtain ⟨last,lastCount⟩ := exit_public same left right
  refine ⟨exitState u,exitState v,(seedEvents s ++ es) ++ observations leave u,
    ⟨(pa.append px).append (left.exit_path),left.result l⟩,⟨?_,right.result r⟩,?_⟩
  · rw [first,last]
    exact (pb.append py).append (right.exit_path)
  · rw [List.length_append,List.length_append,firstCount]
    exact Nat.add_le_add (Nat.add_le_add_left n 1) lastCount

end Crypto.Kzg.Evaluate.RISCV64
