import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Scan
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open Crypto.Baseline (Address Region)
open Crypto.Kzg.CellChallenge (Entry EncodedRequest Geometry)
open Crypto.Reference.KzgCellIndices (check)

namespace Request

def commitOK (q : Request) (i : Fin q.m) :=
  Crypto.KzgValidateG1.status q.commitments[i.val] = 0

def indexOK (q : Request) (i : Fin q.n) := q.commitmentIndices[i.val].toNat < q.m

def proofOK (q : Request) (i : Fin q.proofs.size) :=
  Crypto.KzgValidateG1.status q.proofs[i.val] = 0

def cellOK (q : Request) (i : Fin q.cells.size) :=
  BlobToPoly.status (fields q.cells[i.val]) = 0

end Request

variable {q : Request} {b : Buffers} {mem : Arm64.Memory}

theorem exact_word {w n m : Nat} (size : 24 + w * n < 2^64) (pos : 0 < w)
    (fits : 24 + 8 * m < 2^64) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 m ↔ n = m := by
  have le := Nat.mul_le_mul_right n pos
  rw [Nat.one_mul] at le
  constructor
  · intro eq
    have e := congrArg BitVec.toNat eq
    rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show m < 2^64 by omega)] at e
  · exact congrArg (BitVec.ofNat 64)

theorem Buffers.Headers.lengths (a : b.Headers q mem) (v : b.Valid q) :
    let n := mem.read64 (b.commitmentIndices.region.base + 16#64)
    (mem.read64 (b.cellIndices.region.base + 16#64) = n ∧
     mem.read64 (b.cells.region.base + 16#64) = n ∧
     mem.read64 (b.proofs.region.base + 16#64) = n) ↔ Lengths q := by
  dsimp only
  rw [a.commitmentIndices.2.2,a.cellIndices.2.2,a.cells.2.2,a.proofs.2.2,
    exact_word v.cellIndices.bound (by decide) v.commitmentIndices.bound,
    exact_word v.cells.bound (by decide) v.commitmentIndices.bound,
    exact_word v.proofs.bound (by decide) v.commitmentIndices.bound]
  rfl

theorem Buffers.Payload.in_range (a : b.Payload q mem) (v : b.Valid q) (i : Fin q.n) :
    (mem.read64 (b.commitmentIndices.item 8 i.val).base).toNat < (BitVec.ofNat 64 q.m).toNat ↔
      q.indexOK i := by
  have := v.commitments.bound
  rw [a.commitmentIndex i,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt q.commitmentIndices[i.val].toNat_lt,Nat.mod_eq_of_lt (show q.m < 2^64 by omega)]
  rfl

/-- A complete scan of each list is required only on paths that reach
the next phase. On error the first rejected element suffices. -/
inductive Rejection (q : Request) : BitVec 64 → Prop
  | commitment (i : Fin q.m) (bad : Scanned q.commitOK (some i)) : Rejection q 13
  | index (points : Scanned q.commitOK none)
      (i : Fin q.n) (bad : Scanned q.indexOK (some i)) : Rejection q 17
  | cellIndex (points : Scanned q.commitOK none) (indices : Scanned q.indexOK none)
      (bad : check (indexBytes q.cellIndices) = .cellIndex) : Rejection q 16
  | proof (points : Scanned q.commitOK none) (indices : Scanned q.indexOK none)
      (checked : check (indexBytes q.cellIndices) = .ok)
      (i : Fin q.proofs.size) (bad : Scanned q.proofOK (some i)) : Rejection q 14
  | cell (points : Scanned q.commitOK none) (indices : Scanned q.indexOK none)
      (checked : check (indexBytes q.cellIndices) = .ok) (proofs : Scanned q.proofOK none)
      (i : Fin q.cells.size) (bad : Scanned q.cellOK (some i)) : Rejection q 10

theorem Rejection.result {status : BitVec 64} (h : Rejection q status) (ready : b.Ready q) :
    reference b.scratch.bytes q = (status,none) := by
  have fail {k : BitVec 64} (path : Validation q k) (nz : k ≠ 0) :
      reference b.scratch.bytes q = (k,none) := by
    rw [validation_result ready.capacity path,if_neg nz]
  have len := ready.lengths
  cases h with
  | commitment i bad => exact fail (.commitment len fun ok => bad.invalid (ok i)) (by decide)
  | index p i bad => exact fail (.commitmentIndex len p.valid fun ok => bad.invalid (ok i)) (by decide)
  | cellIndex p r bad =>
    exact fail (.cellIndex len p.valid r.valid (by rw [bad];decide)) (by decide)
  | proof p r c i bad =>
    exact fail (.proof len p.valid r.valid c fun ok => bad.invalid (ok i)) (by decide)
  | cell p r c ps i bad =>
    exact cell_failure ready.capacity (.accepted len p.valid r.valid c ps.valid) i bad.invalid

structure Accepted (q : Request) : Prop where
  commitments : Scanned q.commitOK none
  indices : Scanned q.indexOK none
  checked : check (indexBytes q.cellIndices) = .ok
  proofs : Scanned q.proofOK none
  cells : Scanned q.cellOK none

theorem Accepted.launch (h : Accepted q) (ready : b.Ready q)
    {code : List Region} {stack : Region} (env : b.Boundary q.m code stack)
    (limit : 48 + 48 * q.m + 2112 * q.n < 2^61)
    (raw : b.Payload q mem) (prepared : b.Prepared q mem) :
    ∃ es : Array Entry, es.size = q.n ∧
      EncodedRequest mem ⟨q.commitments,es⟩ (b.layout q.m es.size) ∧
      Geometry ⟨q.commitments,es⟩ (b.layout q.m es.size) code b.field.base
        ((b.work q.m q.n).base + 8#64) stack ∧
      reference b.scratch.bytes q =
        (0,some (FrToBytes.referenceBytes (CellChallenge.referenceBytes q.commitments es))) := by
  obtain ⟨es,sz,req,result⟩ := ready_for_hash ready.capacity
    (.accepted ready.lengths h.commitments.valid h.indices.valid h.checked h.proofs.valid)
    h.cells.valid raw prepared
  exact ⟨es,sz,req,ready.geometry env es sz limit,result⟩

#print axioms Buffers.Headers.lengths
#print axioms Buffers.Payload.in_range
#print axioms Rejection.result
#print axioms Accepted.launch
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
