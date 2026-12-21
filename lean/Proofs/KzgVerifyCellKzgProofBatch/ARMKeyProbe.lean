import Proofs.KzgVerifyCellKzgProofBatch.ARMKeyCompareTrace
import Proofs.KzgVerifyCellKzgProofBatch.Lookup

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Path)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 (State)

structure Probe (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : State) : Prop extends Check c s where
  lt : j < keys.size
  le : j ≤ Lookup.position keys key
  stored : (readWords s.mem (first s)).bytes = keys[j].bytes
  current : (readWords s.mem (second s)).bytes = key.bytes

variable {c : Context} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}
  {s t : State}

theorem Probe.found (h : Probe c keys key j s) : matchesKey s ↔ j = Lookup.position keys key := by
  rw [matchesKey,h.stored,h.current]
  exact Lookup.inspect h.lt h.le

theorem Probe.branch (h : Probe c keys key j s) :
    (checked s).pc = c.base + (if j = Lookup.position keys key then 488#64 else 456#64) := by
  split
  · rename_i eq
    exact h.toCheck.result.hit (h.found.mpr eq)
  · rename_i ne
    exact h.toCheck.result.miss (mt h.found.mp ne)

theorem Probe.paired (h : Probe c keys key j s) (g : Probe c keys key j t)
    (stack : s.sp = t.sp) (lhs : first s = first t) (rhs : second s = second t) :
    ∃ log, Path c s log (checked s) ∧ Path c t log (checked t) ∧ log.length = 23 ∧
      (checked s).pc = (checked t).pc := by
  obtain ⟨log,a,b,n⟩ := h.toCheck.paired g.toCheck stack lhs rhs (h.found.trans g.found.symm)
  exact ⟨log,a,b,n,h.branch.trans g.branch.symm⟩

#print axioms Probe.found
#print axioms Probe.branch
#print axioms Probe.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
