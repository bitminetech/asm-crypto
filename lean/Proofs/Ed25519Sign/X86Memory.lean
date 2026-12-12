import Proofs.Ed25519Sign.X86ExpandReplay
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedImage)

theorem loaded_slice {before after : Cpu} {region : Region} {code : List (Array UInt8)}
    (valid : region.Valid) (offset : Nat) (within : offset + byteLength code ≤ region.bytes)
    (stable : ∀ p, region.Contains p → after.mem.read p = before.mem.read p)
    (atStart : loaded code (region.base + BitVec.ofNat 64 offset) before) :
    loaded code (region.base + BitVec.ofNat 64 offset) after := by
  intro j fits
  change UInt8.ofBitVec (after.mem.read (region.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j)) = _
  rw [stable]
  · exact atStart j fits
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)

theorem readWord_slice {before after : Cpu} {region : Region}
    (valid : region.Valid) (offset : Nat) (within : offset + 8 ≤ region.bytes)
    (stable : ∀ p, region.Contains p → after.mem.read p = before.mem.read p) :
    after.mem.readSize .q (region.base + BitVec.ofNat 64 offset) =
      before.mem.readSize .q (region.base + BitVec.ofNat 64 offset) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have same := stable _ (caller_region_contains_offset _ valid (offset + i.val) (by have := i.isLt; omega))
  simp [byteView, Arm64.Memory.ofFn, same]

set_option maxRecDepth 12000 in
theorem shaImage_transfer {base : Val} {before after : Cpu} (code : LinkedImage base before)
    (valid : (⟨base, 2624⟩ : Region).Valid)
    (stable : ∀ p, (⟨base, 2624⟩ : Region).Contains p → after.mem.read p = before.mem.read p) :
    LinkedImage base after := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [BitVec.add_zero] using loaded_slice valid 0 (by dsimp; decide +kernel) stable
      (by simpa only [BitVec.add_zero] using code.wrapper)
  · exact loaded_slice valid 80 (by dsimp; decide +kernel) stable code.initCode
  · exact loaded_slice valid 176 (by dsimp; decide +kernel) stable code.stream
  · exact loaded_slice valid 496 (by dsimp; decide +kernel) stable code.finish
  · exact loaded_slice valid 784 (by dsimp; decide +kernel) stable code.compress
  · intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, readWord_slice valid _ (by change _ ≤ 2624; have := i.isLt; omega) stable]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using code.initial i
  · intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, readWord_slice valid _ (by change _ ≤ 2624; have := i.isLt; omega) stable]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using code.constants i

#print axioms shaImage_transfer

end Crypto.Ed25519.Sign.X86_64
