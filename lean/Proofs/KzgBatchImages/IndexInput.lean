import Proofs.KzgVerifyBlobKzgProofBatch.ListBuffer
import Proofs.KzgCellIndices.ReadFootprint
import Proofs.KzgVerifyCellKzgProofBatch.Counts
import Proofs.KzgVerifyCellKzgProofBatch.Validation
import Proofs.KzgRecoverCellsAndKzgProofs.Counts

set_option autoImplicit false
namespace Crypto.Kzg.BatchImages.IndexCheck

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.KzgCellIndices (inputs encodeIndex indicesRegion)
open Crypto.Reference.KzgCellIndices
open VerifyBlobKzgProofBatch (ListBuffer)
open BatchResult (required)

inductive Request where
  | cell (v : VerifyCellKzgProofBatch.Input)
  | recover (v : RecoverCellsAndKzgProofs.Input)

namespace Request
def indices : Request → List IndexBytes
  | .cell v => v.indices
  | .recover v => v.indices

def Accepted : Request → Prop
  | .cell v => required v.commitments.size ≤ v.capacity ∧ VerifyCellKzgProofBatch.Counts.Matches v
  | .recover v => required 0 ≤ v.capacity ∧ RecoverCellsAndKzgProofs.route v = .proceed

def Continue : Request → Prop
  | .cell v => VerifyCellKzgProofBatch.Ready v
  | .recover v => required 0 ≤ v.capacity ∧ v.cells.size = v.indices.length ∧
      64 ≤ v.indices.length ∧ v.indices.length ≤ 128 ∧ check v.indices = .ok

def Reject : Request → Prop
  | .cell v => VerifyCellKzgProofBatch.reference v = (16,none)
  | .recover v => RecoverCellsAndKzgProofs.reference v = (16,none)

def Result (q : Request) (rc : Address) :=
  (rc = 0 ∧ q.Continue) ∨ (rc = 16 ∧ q.Reject ∧ check q.indices = .cellIndex)

theorem result {q : Request} (h : q.Accepted) :
    q.Result (BitVec.ofNat 64 (upstreamStatus q.indices)) := by
  rw [← check_number_upstream]
  unfold Result
  cases q with
  | cell v =>
    obtain ⟨space,c,p,i⟩ := h
    simp only [indices]
    cases eq : check v.indices with
    | ok => exact .inl ⟨rfl,space,c,p,i,eq⟩
    | cellIndex =>
      exact .inr ⟨rfl,VerifyCellKzgProofBatch.invalid_index v space c p i eq,rfl⟩
  | recover v =>
    obtain ⟨space,route⟩ := h
    have counts := RecoverCellsAndKzgProofs.decision v space
    rw [route] at counts
    obtain ⟨same,lo,hi⟩ := counts
    simp only [indices]
    cases eq : check v.indices with
    | ok => exact .inl ⟨rfl,space,same,lo,hi,eq⟩
    | cellIndex =>
      exact .inr ⟨rfl,RecoverCellsAndKzgProofs.invalid_index v space same lo hi eq,rfl⟩
end Request

def data (b : ListBuffer) (q : Request) := (b.payload 8 q.indices.length).base
def count (b : ListBuffer) := regionSlice b.area 16 8

structure Stored (b : ListBuffer) (q : Request) (m : Arm64.Memory) : Prop where
  valid : b.Valid 8 q.indices.length
  header : b.Stored q.indices.length m
  words : ∀ i : Fin q.indices.length,
    (m.read64 (data b q + BitVec.ofNat 64 (8 * i.val))).toNat = indexValue q.indices[i.val]

namespace Stored
variable {b : ListBuffer} {q : Request} {m : Arm64.Memory}

theorem decode (h : Stored b q m) : inputs m.read64 (data b q) q.indices.length = q.indices := by
  apply List.ext_getElem
  · simp
  intro i _ hi
  simp only [inputs,List.getElem_map,List.getElem_range,encodeIndex,h.words ⟨i,hi⟩,
    indexValue,EthLib.Base.ByteOrder.toLE_ofLE]

theorem address (h : Stored b q m) :
    b.area.base + m.read64 (b.area.base + 8) = data b q := h.header.address 8

theorem field (h : Stored b q m) :
    (count b).Valid ∧ (count b).base.toNat % 8 = 0 ∧
      ∀ p, (count b).Contains p → b.area.Contains p := by
  have fits : 16 + 8 ≤ b.area.bytes := by
    have := h.valid.header
    have := h.valid.fits
    omega
  refine ⟨regionSlice_valid _ _ _ h.valid.valid fits,?_,regionSlice_inside _ _ _ h.valid.valid fits⟩
  have := h.valid.aligned
  change (b.area.base + 16#64).toNat % 8 = 0
  rw [BitVec.toNat_add,show (16#64).toNat = 16 by decide]
  omega

theorem extent (h : Stored b q m) :
    (indicesRegion (data b q) q.indices.length).Valid ∧
    ∀ p, (indicesRegion (data b q) q.indices.length).Contains p → b.area.Contains p :=
  ⟨h.valid.payload,h.valid.inside⟩

#print axioms Request.result
#print axioms decode
#print axioms address
#print axioms field
#print axioms extent
end Stored
end Crypto.Kzg.BatchImages.IndexCheck
