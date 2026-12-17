import Proofs.KzgProofImpl.ARMPlatform
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (InstructionObservation)}

def instructionBound (c : Context) := linearBound c + 16

theorem local_pair (same : Public c d) (a : Invocation rom c st) (b : Invocation rom d st')
    (eq : point c = point d)
    (poly : c.req.eval.polynomial (view c.entry) = d.req.eval.polynomial (view d.entry)) (lr : c.entry.readReg64 .lr = d.entry.readReg64 .lr) :
    ∃ u v fs, c.Path c.entry fs u ∧ d.Path d.entry fs v ∧
      fs.length ≤ instructionBound c ∧ Result c st u ∧ Result d st' v := by
  obtain ⟨s,t,es,p,q,h,g,n⟩ := through_linear same a b eq poly
  obtain ⟨events,bound⟩ := exit_public same h g a.link b.link lr
  have left := p.path.append (h.exit_path a.link)
  have right := q.path.append (g.exit_path b.link)
  rw [← events] at right
  refine ⟨_,_,_,left,right,?_,h.result a.link,g.result b.link⟩
  rw [List.length_append]
  exact Nat.add_le_add n bound

#print axioms local_pair

end Crypto.Kzg.ProofImpl.ARM64
