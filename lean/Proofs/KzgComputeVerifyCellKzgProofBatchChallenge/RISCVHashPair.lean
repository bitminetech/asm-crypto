import Proofs.KzgCellChallenge.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.HashEntry

open Crypto.Baseline (Address CallAccess)
open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.RISCV64.SailPort (Machine)

variable {base : Address} {image : Image}

structure Run (c : Enough image base) (env : c.Environment)
    (events : List (List Crypto.RISCV64.Access)) (out : (Crypto.RISCV64.CPU × Machine)) : Prop where
  path : c.Execution env events out
  bound : events.length ≤ 15 + instructionBound c.args
  result : c.Result out.1
  allowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess c.scope (Crypto.RISCV64.memoryEvent a)

theorem scheduled_pair {c d : Enough image base} (same : Public c.toEntry d.toEntry)
    (left : c.Environment) (right : d.Environment) :
    ∃ es a b, Run c left es a ∧ Run d right es b := by
  obtain ⟨a,first,p,runA,boundA,resA,accessA⟩ := c.run left
  obtain ⟨b,second,r,runB,boundB,resB,accessB⟩ := d.run right
  have eq := trace_public (Public.enough same) p r
  have head : c.head = d.head := same.head
  rw [← eq,← head] at runB boundB accessB
  exact ⟨c.head ++ first,a,b,⟨runA,boundA,resA,accessA⟩,⟨runB,boundB,resB,accessB⟩⟩

#print axioms scheduled_pair
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.HashEntry
