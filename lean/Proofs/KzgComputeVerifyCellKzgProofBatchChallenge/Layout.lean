import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Pipeline
import Proofs.KzgCellChallenge.Request

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

structure ListBuffer where
  region : Region
  offset : Nat

namespace ListBuffer

def data (b : ListBuffer) := b.region.base + BitVec.ofNat 64 b.offset

def payload (b : ListBuffer) (stride count : Nat) : Region := ⟨b.data,stride*count⟩

def item (b : ListBuffer) (stride i : Nat) : Region :=
  ⟨b.data + BitVec.ofNat 64 (stride * i),stride⟩

structure Valid (b : ListBuffer) (stride count : Nat) : Prop where
  extent : b.region.Valid
  aligned : b.region.base.toNat % 8 = 0
  size : b.region.bytes < 2^64
  header : 24 ≤ b.offset
  multiple : b.offset % 8 = 0
  room : b.offset + stride * count ≤ b.region.bytes

def Header (b : ListBuffer) (read : Address → Address) (count : Nat) : Prop :=
  read b.region.base = BitVec.ofNat 64 b.region.bytes ∧
  read (b.region.base + 8#64) = BitVec.ofNat 64 b.offset ∧
  read (b.region.base + 16#64) = BitVec.ofNat 64 count

variable {b : ListBuffer} {w n : Nat}

theorem Valid.bound (h : b.Valid w n) : 24 + w * n < 2^64 :=
  lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_right h.header _) h.room) h.size

theorem Valid.validData (h : b.Valid w n) : (b.payload w n).Valid :=
  regionSlice_valid b.region b.offset _ h.extent h.room

theorem Valid.inside (h : b.Valid w n) :
    ∀ p, (b.payload w n).Contains p → b.region.Contains p :=
  regionSlice_inside b.region b.offset _ h.extent h.room

theorem Valid.validItem (h : b.Valid w n) {i : Nat} (idx : i < n) :
    (b.item w i).Valid :=
  regionSlice_valid (b.payload w n) (w * i) w h.validData
    (by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left w idx)

theorem Valid.item_inside (h : b.Valid w n) {i : Nat} (idx : i < n) :
    ∀ p, (b.item w i).Contains p → b.region.Contains p :=
  fun p hit => h.inside p (regionSlice_inside (b.payload w n) (w * i) w h.validData
    (by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left w idx) p hit)

theorem Valid.alignedData (h : b.Valid w n) : b.data.toNat % 8 = 0 := by
  have off := h.room
  have size := h.size
  rw [data, BitVec.toNat_add, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : b.offset < 2^64)]
  have := h.aligned
  have := h.multiple
  omega

theorem Valid.alignedItem (h : b.Valid w n) (multiple : w % 8 = 0) {i : Nat} (idx : i < n) :
    (b.item w i).base.toNat % 8 = 0 := by
  have total := h.bound
  have step := Nat.mul_le_mul_left w (Nat.le_of_lt idx)
  have al : w * i % 8 = 0 := by rw [Nat.mul_mod,multiple];simp
  have := h.alignedData
  simp only [item,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end ListBuffer

structure Buffers where
  commitments : ListBuffer
  commitmentIndices : ListBuffer
  cellIndices : ListBuffer
  cells : ListBuffer
  proofs : ListBuffer
  scratch : Region
  challenge : Address

namespace Buffers

def shared (b : Buffers) := [b.commitments.region,b.commitmentIndices.region,
  b.cellIndices.region,b.cells.region,b.proofs.region]
def output (b : Buffers) : Region := ⟨b.challenge,32⟩
def header (b : Buffers) := regionSlice b.scratch 0 8
def request (b : Buffers) := regionSlice b.scratch 8 56
def field (b : Buffers) := regionSlice b.scratch 72 32
def point (b : Buffers) := regionSlice b.scratch 104 144
def values (b : Buffers) := regionSlice b.scratch 248 2048
def table (b : Buffers) (m : Nat) := regionSlice b.scratch 2296 (8*m)
def work (b : Buffers) (m n : Nat) :=
  regionSlice b.scratch (2296+8*m) (CellChallenge.scratchBytes m n)

structure Valid (b : Buffers) (q : Request) : Prop where
  commitments : b.commitments.Valid 48 q.m
  commitmentIndices : b.commitmentIndices.Valid 8 q.n
  cellIndices : b.cellIndices.Valid 8 q.cellIndices.size
  cells : b.cells.Valid 2048 q.cells.size
  proofs : b.proofs.Valid 48 q.proofs.size
  scratch : b.scratch.Valid
  header : 8 ≤ b.scratch.bytes
  representable : b.scratch.bytes < 2^64
  scratchAligned : b.scratch.base.toNat % 8 = 0
  output : b.output.Valid
  resultAligned : b.challenge.toNat % 8 = 0
  separate : b.scratch.Disjoint b.output
  independent : ∀ r ∈ b.shared, b.scratch.Disjoint r ∧ b.output.Disjoint r

variable {q : Request} {b : Buffers}

theorem Valid.gate (h : b.Valid q) (capacity : Address) (read : capacity.toNat = b.scratch.bytes) :
    (capacity >>> 13).toNat < (BitVec.ofNat 64 q.m + BitVec.ofNat 64 q.n + 256#64).toNat ↔
      b.scratch.bytes < required q :=
  (capacity_gate q capacity h.commitments.bound h.commitmentIndices.bound).trans (by rw [read])

structure Ready (b : Buffers) (q : Request) : Prop extends b.Valid q where
  capacity : required q ≤ b.scratch.bytes
  lengths : Lengths q

theorem Ready.inside (h : b.Ready q) :
    ∀ r ∈ [b.header,b.request,b.field,b.point,b.values,b.table q.m,b.work q.m q.n],
      r.Valid ∧ ∀ p, r.Contains p → b.scratch.Contains p := by
  have fit := workspace_fits q _ h.capacity
  intro r hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨regionSlice_valid _ _ _ h.scratch (by omega),regionSlice_inside _ _ _ h.scratch (by omega)⟩

end Buffers
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
