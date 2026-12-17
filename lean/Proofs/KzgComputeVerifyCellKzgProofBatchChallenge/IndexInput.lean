import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Ownership
import Proofs.KzgCellIndices.ReadFootprint

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.KzgCellIndices (inputs indicesRegion encodeIndex)
open Crypto.Reference.KzgCellIndices (check upstreamStatus check_number_upstream)

def indexCount (b : Buffers) := regionSlice b.request 16 8

variable {b : Buffers} {q : Request} {m : Arm64.Memory}

theorem Ready.indexCount (h : b.Ready q) :
    b.indexCount.Valid ∧ b.indexCount.base.toNat % 8 = 0 ∧
    ∀ p, b.indexCount.Contains p → b.scratch.Contains p := by
  obtain ⟨valid,align,inside⟩ := h.slices (r := b.request)
    (List.mem_append_left _ (by simp [localReads]))
  have fit : 16 + 8 ≤ b.request.bytes := by change 16+8 ≤ 56;decide
  refine ⟨regionSlice_valid _ _ _ valid fit,?_,fun p hit => inside p
    (regionSlice_inside _ _ _ valid fit p hit)⟩
  change (b.request.base + 16#64).toNat % 8 = 0
  rw [BitVec.toNat_add,show (16#64).toNat = 16 by decide]
  omega

theorem Ready.extent (h : b.Ready q) :
    (indicesRegion b.cellIndices.data q.n).Valid ∧
    ∀ p, (indicesRegion b.cellIndices.data q.n).Contains p → b.cellIndices.region.Contains p := by
  rw [← h.lengths.1]
  exact ⟨h.cellIndices.validData,h.cellIndices.inside⟩

theorem Ready.count (h : b.Ready q) {word : Address} (eq : word = BitVec.ofNat 64 q.n) :
    word.toNat = q.n := by
  have := h.commitmentIndices.bound
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Payload.indices (raw : b.Payload q m) (h : b.Ready q) :
    inputs m.read64 b.cellIndices.data q.n = indexBytes q.cellIndices := by
  rw [← h.lengths.1]
  apply List.ext_getElem
  · simp [indexBytes]
  intro i hi _
  have lt : i < q.cellIndices.size := by simpa using hi
  have val := raw.cellIndex ⟨i,lt⟩
  change m.read64 (b.cellIndices.data + BitVec.ofNat 64 (8 * i)) =
    BitVec.ofNat 64 q.cellIndices[i].toNat at val
  simp only [inputs,indexBytes,List.getElem_map,List.getElem_range,Array.getElem_toList,
    val,encodeIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt q.cellIndices[i].toNat_lt]

theorem Payload.upstream (raw : b.Payload q m) (h : b.Ready q) :
    upstreamStatus (inputs m.read64 b.cellIndices.data q.n) =
      (check (indexBytes q.cellIndices)).number := by
  rw [raw.indices h,check_number_upstream]

#print axioms Payload.upstream
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers
