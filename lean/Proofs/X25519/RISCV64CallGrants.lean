import Proofs.X25519.RISCV64TopReplay
import Proofs.X25519.RISCV64WorkChain
import Proofs.X25519.RISCV64SwapCall

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Poly1305.RISCV64 (LeafImage LeafGrants CodeGrants)

theorem InverseArea.local_read {s : CPU} (area : InverseArea s) (offset count : Nat) (fits : offset + count ≤ 752) :
    s.mem.canRead ((inverseArea (s.reg 2)).base + BitVec.ofNat 64 offset) count = true := by
  exact caller_region_read s.mem _ area.valid area.read offset count fits

theorem InverseArea.local_write {s : CPU} (area : InverseArea s) (offset count : Nat) (fits : offset + count ≤ 752) :
    s.mem.canWrite ((inverseArea (s.reg 2)).base + BitVec.ofNat 64 offset) count = true := by
  exact caller_region_write s.mem _ area.valid area.write offset count fits

theorem InverseArea.at_slot {s : CPU} (slot : Slot) :
    (inverseArea (s.reg 2)).base + BitVec.ofNat 64 (240 + slot.offset) = s.reg 2 + BitVec.ofNat 64 slot.offset := by
  unfold inverseArea
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact congrArg (· + BitVec.ofNat 64 slot.offset) (BitVec.sub_add_cancel (s.reg 2) 240#64)

theorem InverseArea.slot_read {s : CPU} (area : InverseArea s) (slot : Slot) :
    s.mem.canRead (s.reg 2 + BitVec.ofNat 64 slot.offset) 32 = true := by
  rw [← InverseArea.at_slot (s := s) slot]
  exact area.local_read _ _ (by cases slot <;> decide)

theorem InverseArea.slot_write {s : CPU} (area : InverseArea s) (slot : Slot) :
    s.mem.canWrite (s.reg 2 + BitVec.ofNat 64 slot.offset) 32 = true := by
  rw [← InverseArea.at_slot (s := s) slot]
  exact area.local_write _ _ (by cases slot <;> decide)

theorem InverseArea.slot_align {s : CPU} (area : InverseArea s) (slot : Slot) :
    (s.reg 2 + BitVec.ofNat 64 slot.offset).toNat % 8 = 0 := by
  have stack := area.aligned
  have off : (BitVec.ofNat 64 slot.offset).toNat % 8 = 0 := by cases slot <;> decide
  simp only [BitVec.toNat_add]
  omega

theorem call_leaf_grants {base : Addr} {s : CPU} {i : Fin 24} {image : LeafImage} {entry : Addr}
    (area : InverseArea s) (effect : CallEffect base i s)
    (place : CodeGrants image.instructions entry (called i s)) (src dst : Slot)
    (source : image.source (called i s) = s.reg 2 + BitVec.ofNat 64 src.offset)
    (target : image.target (called i s) = s.reg 2 + BitVec.ofNat 64 dst.offset)
    (lengthSource : image.sourceBytes = 32) (lengthTarget : image.targetBytes = 32)
    (alignment : image.sourceWidth.bytes = 8) :
    LeafGrants image entry (called i s) := by
  refine ⟨place.align, place.executable, ?_, ?_, ?_, ?_⟩
  · rw [effect.memory, source, lengthSource]
    exact area.slot_read src
  · rw [source, alignment]
    exact area.slot_align src
  · rw [target]
    exact area.slot_align dst
  · rw [effect.memory, target, lengthTarget]
    exact area.slot_write dst

end Crypto.X25519.Ladder.RISCV64
