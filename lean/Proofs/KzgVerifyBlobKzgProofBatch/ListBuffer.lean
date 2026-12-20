import Proofs.KzgVerifyBlobKzgProofBatch.ValidationInput

set_option autoImplicit false
namespace Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

/-- List descriptors retain the whole allocation, including caller-selected padding. -/
structure ListBuffer where
  area : Region
  offset : Nat

namespace ListBuffer

def payload (b : ListBuffer) (width count : Nat) :=
  regionSlice b.area b.offset (width * count)

structure Valid (b : ListBuffer) (width count : Nat) : Prop where
  valid : b.area.Valid
  size : b.area.bytes < 2^64
  aligned : b.area.base.toNat % 8 = 0
  header : 24 ≤ b.offset
  multiple : b.offset % 8 = 0
  fits : b.offset + width * count ≤ b.area.bytes

structure Stored (b : ListBuffer) (count : Nat) (m : Arm64.Memory) : Prop where
  size : (m.read64 b.area.base).toNat = b.area.bytes
  offset : (m.read64 (b.area.base + 8#64)).toNat = b.offset
  countField : (m.read64 (b.area.base + 16#64)).toNat = count

variable {b : ListBuffer} {width count : Nat} {m : Arm64.Memory} {r : Region}

theorem Valid.extent (h : b.Valid width count) : 24 + width * count < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right h.header _) (Nat.lt_of_le_of_lt h.fits h.size)

theorem Valid.payload (h : b.Valid width count) : (b.payload width count).Valid :=
  regionSlice_valid _ _ _ h.valid h.fits

theorem Valid.alignment (h : b.Valid width count) :
    (b.payload width count).base.toNat % 8 = 0 := by
  have := h.aligned
  have := h.multiple
  simp only [ListBuffer.payload,regionSlice,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Valid.inside (h : b.Valid width count) (q : Address)
    (hit : (b.payload width count).Contains q) : b.area.Contains q :=
  regionSlice_inside _ _ _ h.valid h.fits q hit

theorem Valid.separate (h : b.Valid width count) (away : b.area.Disjoint r) :
    (b.payload width count).Disjoint r :=
  fun q hit => away q ⟨h.inside q hit.1,hit.2⟩

theorem Valid.afterHeader (h : b.Valid width count) :
    (regionSlice b.area 0 24).Disjoint (b.payload width count) :=
  regionSlices_disjoint _ _ _ _ _ h.valid h.header h.fits

theorem Stored.address (h : b.Stored count m) (width : Nat) :
    b.area.base + m.read64 (b.area.base + 8#64) = (b.payload width count).base := by
  simp [payload,regionSlice,← h.offset]

#print axioms Valid.extent
#print axioms Valid.payload
#print axioms Valid.alignment
#print axioms Valid.inside
#print axioms Valid.separate
#print axioms Valid.afterHeader
#print axioms Stored.address
end ListBuffer
end Crypto.Kzg.VerifyBlobKzgProofBatch
