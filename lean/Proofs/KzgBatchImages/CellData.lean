import Proofs.KzgBatchImages.IndexInput
import Proofs.KzgVerifyBlobKzgProofBatch.CallerData

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.BatchImages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.ChaCha20 (readBytes)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset caller_region_read)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open VerifyBlobKzgProofBatch (ListBuffer)
open IndexCheck (Request Stored)
open EthLib.Cryptography.Kzg (Cell)

def IndexCheck.Request.cells : Request → Array Cell
  | .cell v => v.cells
  | .recover v => v.cells

structure CellData (indices cells : ListBuffer) (q : Request) (m : Arm64.Memory) : Prop where
  indicesStored : Stored indices q m
  extent : cells.Valid 2048 q.cells.size
  header : cells.Stored q.cells.size m
  rows : ∀ i (lt : i < q.cells.size),
    readBytes m (cells.item 2048 q.cells.size i).base 2048 = q.cells[i]

variable {b c : ListBuffer} {q : Request} {m n : Arm64.Memory}

theorem IndexCheck.Stored.keep (h : Stored b q m) (same : Unchanged m n b.area) :
    Stored b q n := by
  refine ⟨h.valid,h.header.keep h.valid same,?_⟩
  intro i
  obtain ⟨ok,inside⟩ := h.valid.item i.isLt
  exact (congrArg BitVec.toNat (BlsPairingCheck.keep_word (same.sub inside) ok)).trans (h.words i)

theorem CellData.keep (h : CellData b c q m) (indices : Unchanged m n b.area)
    (cells : Unchanged m n c.area) : CellData b c q n := by
  refine ⟨h.indicesStored.keep indices,h.extent,h.header.keep h.extent cells,?_⟩
  intro i lt
  obtain ⟨ok,inside⟩ := h.extent.item lt
  rw [← h.rows i lt]
  apply Vector.ext
  intro j hj
  simp only [readBytes,Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (cells _ (inside _
    (caller_region_contains_offset _ ok j hj))))

theorem header_read {width count : Nat} (valid : b.Valid width count)
    (read : ∀ p, b.area.Contains p → m.canRead p 1 = true) (off : Nat) (fits : off + 8 ≤ 24) :
    m.canRead (b.area.base + BitVec.ofNat 64 off) 8 = true := by
  have := valid.header
  have := valid.fits
  exact caller_region_read m b.area valid.valid read off 8 (by omega)

theorem CellData.pointers (h : CellData b c q m) :
    b.area.base + m.read64 (b.area.base + 8) = IndexCheck.data b q ∧
    c.area.base + m.read64 (c.area.base + 8) = (c.payload 2048 q.cells.size).base :=
  ⟨h.indicesStored.address,h.header.address _⟩

theorem CellData.counts (h : CellData b c q m) :
    (m.read64 (b.area.base + 16)).toNat = q.indices.length ∧
    (m.read64 (c.area.base + 16)).toNat = q.cells.size :=
  ⟨h.indicesStored.header.countField,h.header.countField⟩

#print axioms IndexCheck.Stored.keep
#print axioms CellData.keep
#print axioms header_read
#print axioms CellData.pointers
#print axioms CellData.counts
end Crypto.Kzg.BatchImages
