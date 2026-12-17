import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Install

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice)
open Arm64 (Memory)

theorem ListBuffer.scaled (b : ListBuffer) (i stride : Nat) :
    BitVec.ofNat 64 i * BitVec.ofNat 64 stride + b.data = (b.item stride i).base := by
  simp only [item,BitVec.ofNat_mul,BitVec.mul_comm,BitVec.add_comm]

theorem ListBuffer.shifted (b : ListBuffer) (i shift : Nat) :
    b.data + (BitVec.ofNat 64 i <<< shift) = (b.item (2^shift) i).base := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  have e : BitVec.twoPow 64 shift = BitVec.ofNat 64 (2^shift) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow,BitVec.toNat_ofNat]
  simp only [item,BitVec.ofNat_mul,BitVec.mul_comm,e]

namespace Buffers

theorem point_base (b : Buffers) : b.request.base + 96#64 = b.point.base := by
  change b.scratch.base + 8#64 + 96#64 = b.scratch.base + 104#64
  rw [BitVec.add_assoc]
  rfl

theorem values_base (b : Buffers) : b.request.base + 240#64 = b.values.base := by
  change b.scratch.base + 8#64 + 240#64 = b.scratch.base + 248#64
  rw [BitVec.add_assoc]
  rfl

theorem slot_base (b : Buffers) (m i : Nat) :
    b.request.base + 2288#64 + (BitVec.ofNat 64 i <<< 3) = (b.slot m i).base := by
  rw [b.table_base m,BitVec.shiftLeft_eq_mul_twoPow]
  simp only [slot,regionSlice,BitVec.ofNat_mul]
  bv_omega

theorem indexed_slot (b : Buffers) (m i : Nat) :
    b.request.base + BitVec.ofNat 64 i * 8#64 + 2288#64 = (b.slot m i).base := by
  rw [← slot_base,BitVec.shiftLeft_eq_mul_twoPow]
  bv_omega

theorem reverse_slot (b : Buffers) (m i : Nat) :
    (BitVec.ofNat 64 i <<< 3) + (2288#64 + b.request.base) = (b.slot m i).base := by
  rw [← slot_base]
  bv_omega

theorem Ready.slot_writable {b : Buffers} {q : Request} (h : b.Ready q) (i : Fin q.m)
    (mem : Memory) (grants : ∀ p, b.scratch.Contains p → mem.canWrite p 1 = true) :
    mem.canWrite (b.slot q.m i.val).base 8 = true := by
  have table := (h.inside (b.table q.m) (by simp)).2
  obtain ⟨valid,inside⟩ := h.slot i
  simpa using Crypto.ARM64.Imported.caller_region_write mem (b.slot q.m i.val) valid
    (fun p hit => grants p (table _ (inside p hit))) 0 8 (Nat.le_refl _)

end Buffers
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
