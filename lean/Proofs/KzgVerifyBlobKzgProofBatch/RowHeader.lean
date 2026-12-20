import Proofs.KzgVerifyBlobKzgProofBatch.RowWrites
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow

open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsPairingCheck (outside_store read_stored)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.Kzg (Blob Bytes48)

structure Header (r : BlobRow) (m t : Arm64.Memory) (size : Address) : Prop where
  length : t.read64 r.temp.base = size
  stable : ∀ p, r.scratch.Contains p → ¬r.temp.Contains p → t.cells p = m.cells p

variable {r : BlobRow} {m t u w : Arm64.Memory} {size : Address} {d : Column}

theorem header (v : r.Valid) (m : Arm64.Memory) (size : Address) :
    Header r m (m.write64 r.temp.base size) size := by
  have valid : (⟨r.temp.base,8⟩ : Region).Valid := by
    have ok := v.work.1.valid
    change r.temp.Valid at ok
    unfold Region.Valid at ok ⊢
    have len : r.temp.bytes = 393216 := rfl
    simp only at *
    omega
  refine ⟨read_stored _ _ _,?_⟩
  intro p _ away
  refine outside_store _ _ valid p (fun h => away ?_)
  have len : r.temp.bytes = 393216 := rfl
  unfold Region.Contains at *
  simp only at h
  omega

theorem header_push (v : r.Valid) (m : Arm64.Memory) (size ret addr : Address)
    (valid : (⟨addr,8⟩ : Region).Valid) (away : (⟨addr,8⟩ : Region).Disjoint r.scratch) :
    Header r m ((m.write64 r.temp.base size).write64 addr ret) size := by
  have first := header v m size
  have kept (p : Address) (inside : r.scratch.Contains p) :=
    outside_store (m.write64 r.temp.base size) ret valid p (fun hit => away p ⟨hit,inside⟩)
  refine ⟨Eq.trans (read64_eq_of_cells _ ?_) first.length,
    fun p hit off => (kept p hit).trans (first.stable p hit off)⟩
  intro i
  apply kept
  exact v.work.1.inside _ (caller_region_contains_offset _ v.work.1.valid _ (by
    change i.val < 393216
    omega))

theorem Header.then_writes (h : Header r m t size) (next : r.Writes d t u) :
    r.Writes d m u :=
  fun p hit off no => (next p hit off no).trans (h.stable p hit off)

theorem Header.inputs (h : Header r u w size) (v : r.Valid)
    {b : Blob} {c : Bytes48} (parsed : Parsed r b m 0)
    (hash : r.Writes .zs m u) (bytes : readBytes u r.z.base 32 = Challenge.referenceBytes b c) :
    Inputs r b c w := by
  refine BlobRow.inputs v parsed (fun p hit =>
    (h.stable p (v.buffer.inside p hit) (fun t => v.work.2.2.2.1 p ⟨hit,t⟩)).trans (hash.poly v p hit)) ?_
  rw [← bytes]
  apply Vector.ext
  intro i hi
  have inside : r.z.Contains (r.z.base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset r.z v.work.2.1.valid i hi
  have same := h.stable _ (v.work.2.1.inside _ inside)
    (fun tmp => v.work.2.2.2.2.1 _ ⟨tmp,inside⟩)
  simp only [readBytes,Vector.getElem_ofFn,Arm64.Memory.read8,same]

#print axioms header
#print axioms header_push
#print axioms Header.then_writes
#print axioms Header.inputs
end Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow
