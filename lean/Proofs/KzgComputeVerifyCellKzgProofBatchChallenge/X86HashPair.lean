import Proofs.KzgCellChallenge.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.HashEntry

open Crypto.Baseline (Address CallAccess)
open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard

variable {base : Address} {image : Image}

structure Run (c : Enough image base) (env : c.Environment)
    (events : List Crypto.X86_64.Event) (out : X86.Cpu) : Prop where
  path : c.Execution env events out
  bound : events.length ≤ 13 + stepBound image c.args
  result : c.Result out
  allowed : ∀ e ∈ events, CallAccess c.scope (eventAccess e)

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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.HashEntry
