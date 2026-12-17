import Proofs.KzgProofImpl.RISCVSecond
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (List Access)}
variable {j : Session c} {j' : Session d}

def instructionBound (c : Context) :=
  let write := 30 + ((21 + hitMeter c + 1) + (10 + fieldCost .scale))
  let loops := (4096 * (factorCost + 5) + batchCost c + 1) + 4096 * (write + 5)
  (((28 + evalCost c) + domainCost) + loops) + 21 + G1Lincomb.RISCV64.instructionBound 4096 + 16

theorem bound_eq (j : Session c) (o : Session d) :
    linearBound j o + 16 = instructionBound c := rfl

theorem local_pair (same : Public c d) (a : Invocation rom j st) (b : Invocation rom j' st')
    (eq : point c = point d)
    (poly : c.req.eval.polynomial (view c.entry) = d.req.eval.polynomial (view d.entry)) :
    ∃ u v fs, Finished j fs u ∧ Finished j' fs v ∧
      fs.length ≤ instructionBound c ∧ Result c st u ∧ Result d st' v := by
  obtain ⟨s,t,es,p,q,h,g,n⟩ := through_linear same a b eq poly
  obtain ⟨events,bound⟩ := exit_public same h g
  have left := p.finish h.exit_path
  have right := q.finish g.exit_path
  rw [← events] at right
  refine ⟨_,_,_,left,right,?_,h.result a.link,g.result b.link⟩
  rw [List.length_append,← bound_eq j j']
  exact Nat.add_le_add n bound

#print axioms local_pair

end Crypto.Kzg.ProofImpl.RISCV64
