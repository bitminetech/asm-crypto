import Proofs.KzgVerifyCellKzgProofBatch.DomainEntries
import Proofs.KzgVerifyCellKzgProofBatch.DomainShift

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
open Crypto.Baseline (Address)
open Crypto.KzgBitReversal (reversed)
open Crypto.Reference.KzgCellIndices (indexValue)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
open BatchInverse (residue scalar_same)
open RootsOfUnity (element outputRegion)
open Arm64 (Memory)

def slot (p : Address) (i : Nat) := element p (64 * i)

def TableReady (p : Address) (m : Memory) : Prop :=
  ∀ i : Fin 128, residue m (slot p i.val).base = FrInverse.encodeValue (value i)

variable {p : Address} {m t n : Memory}

theorem address (p : Address) (i : Nat) :
    p + (BitVec.ofNat 64 i <<< 11) = (slot p i).base := by
  simp only [slot,element,Crypto.HMACSHA256.regionSlice,outputRegion,BitVec.ofNat_mul]
  bv_omega

theorem prepare (valid : (outputRegion p 8192).Valid)
    (roots : RootsOfUnity.Prefix m p 8192 8192)
    (keep : ∀ q, (outputRegion p 8192).Contains q → t.cells q = m.cells q)
    (eq : Permuted p t n) : TableReady p n := by
  intro i
  let j := reversed 13 (cellIndex i)
  have fit : j.val < 8192 := j.isLt
  have preserved := scalar_same (RootsOfUnity.element_valid valid fit) rfl
    (m := t) (n := m) (fun q hit => keep q (RootsOfUnity.element_contains valid fit hit))
  exact (eq.read (cellIndex i)).trans (preserved.trans (roots _ fit))

theorem TableReady.row (h : TableReady p m)
    {v : Input} {cs : Array KZGCommitment} {es : Array CosetEvals}
    {ps : Array KZGProof} {a : Values} (ok : Values.Valid v cs es ps a)
    {i : Nat} (idx : i < v.indices.length) (len : i < a.shifts.size)
    (valid : indexValue v.indices[i] < 128) :
    residue m (slot p (indexValue v.indices[i])).base = FrInverse.encodeValue a.shifts[i] := by
  rw [selected ok idx len valid]
  exact h ⟨_,valid⟩

#print axioms address
#print axioms prepare
#print axioms TableReady.row
end Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
