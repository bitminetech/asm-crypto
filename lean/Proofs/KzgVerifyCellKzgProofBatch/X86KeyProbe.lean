import Proofs.KzgVerifyCellKzgProofBatch.X86KeyCompareTrace
import Proofs.KzgVerifyCellKzgProofBatch.Lookup

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.X86_64 (byteView)

structure Probe (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : Cpu) : Prop extends Check c s where
  lt : j < keys.size
  le : j ≤ Lookup.position keys key
  stored : (readWords (byteView s.mem) (first s)).bytes = keys[j].bytes
  current : (readWords (byteView s.mem) (second s)).bytes = key.bytes

variable {c : Context} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}
  {s t : Cpu}

theorem Probe.found (h : Probe c keys key j s) : matchesKey s ↔ j = Lookup.position keys key := by
  rw [matchesKey,h.stored,h.current]
  exact Lookup.inspect h.lt h.le

theorem Probe.branch (h : Probe c keys key j s) :
    (checked s).rip = c.base + (if j = Lookup.position keys key then 535#64 else 507#64) := by
  split
  · rename_i eq
    exact h.toCheck.result.hit (h.found.mpr eq)
  · rename_i ne
    exact h.toCheck.result.miss (mt h.found.mp ne)

theorem Probe.paired (h : Probe c keys key j s) (g : Probe c keys key j t)
    (lhs : first s = first t) (rhs : second s = second t) :
    ∃ log, Path c s log (checked s) ∧ Path c t log (checked t) ∧ log.length = 35 ∧
      (checked s).rip = (checked t).rip := by
  obtain ⟨log,a,b,n⟩ := h.toCheck.paired g.toCheck lhs rhs
  exact ⟨log,a,b,n,h.branch.trans g.branch.symm⟩

#print axioms Probe.found
#print axioms Probe.branch
#print axioms Probe.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
