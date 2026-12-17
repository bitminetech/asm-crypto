import Proofs.KzgCellChallenge.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.HashEntry

open Crypto.Baseline (Address CallAccess)
open Crypto.Kzg.CellChallenge.ARM64
open Crypto.Kzg.CellChallenge.ARM64.Qualified
open Crypto.ARM64.Imported (observedAccessEvent)

variable {base : Address} {image : Image}

structure Run (c : Enough image base) (env : c.Environment) (fp : BitVec 32)
    (events : List Crypto.ARM64.Imported.InstructionObservation) (out : Arm64.State) : Prop where
  path : c.Execution env fp events ⟨out,fp⟩
  bound : events.length ≤ c.bound
  result : c.Result out
  allowed : ∀ e ∈ events, CallAccess c.body.scope (observedAccessEvent e)

theorem scheduled_pair {c d : Enough image base} (same : Public c.toEntry d.toEntry)
    (left : c.Environment) (right : d.Environment) (fp fq : BitVec 32) :
    ∃ es a b, Run c left fp es a ∧ Run d right fq es b := by
  obtain ⟨a,first,p,runA,boundA,resA,accessA⟩ := c.execute left fp
  obtain ⟨b,second,r,runB,boundB,resB,accessB⟩ := d.execute right fq
  have eq := trace_public (Public.enough same) p r
  have head : c.head = d.head := same.initial c.front d.front
  rw [← eq,← head] at runB boundB accessB
  exact ⟨c.head ++ first,a,b,⟨runA,boundA,resA,accessA⟩,⟨runB,boundB,resB,accessB⟩⟩

#print axioms scheduled_pair
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.HashEntry
